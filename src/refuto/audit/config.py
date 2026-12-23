"""Read the TOML configuration for a project audit."""
from __future__ import annotations

import tomllib
from collections import Counter
from pathlib import Path
from typing import Annotated, Literal

from pydantic import AfterValidator, Field, ValidationError, ValidationInfo, field_validator, model_validator

from ..checks import statement_protect
from ..checks.dispatch import Step
from ..checks.guard_plan import Supplied
from ..kernel.retain import Theory
from ..release.bindings import Nonempty
from ..release.edits import EditSelection
from ..search import loop
from ..search.agent.adapters import AgentConfig
from .report import STEPS, SearchMode, _Model


type Tier = Literal["fast", "full"]


def _resolve_path(path: Path, info: ValidationInfo) -> Path:
    parent = info.context
    return (parent / path).resolve() if isinstance(parent, Path) else path


type _ConfigPath = Annotated[Path, AfterValidator(_resolve_path)]


class ProjectTable(_Model):
    name: Nonempty | None = None


class SubjectsTable(_Model):
    comparator: tuple[str, ...] = ("comparator.json",)
    declarations: tuple[str, ...] = ()
    only: tuple[str, ...] = ()
    references: _ConfigPath | None = None


class AuditTable(_Model):
    steps: tuple[Step, ...] = STEPS
    tier: Tier = "full"
    guarded_edits: bool = False
    # Test points from each reading's difference from the proved theorem (checks/guard_plan.py): the mechanical
    # refute search and the published guarded edits try them first. Off by default.
    guard_planner: bool = False
    search: SearchMode = "mechanical"
    # The original theorems a separation's edit must keep (kernel/retain.py); `module` is the behaviour before theories.
    theory: Theory = "module"


class EditsTable(_Model):
    sample: _ConfigPath
    selection: EditSelection = "all"
    lean_options: tuple[str, ...] = ()


class SearchTable(_Model):
    heartbeats: int = Field(default=loop.DEFAULT_HEARTBEATS, gt=0)
    random_arm: bool = True
    strong_steps: bool = False
    batch: int = Field(default=8, gt=0)
    stall_after: int = Field(default=loop.DEFAULT_STALL_AFTER, ge=0)


class PlantedTable(_Model):
    sample: _ConfigPath
    reference: _ConfigPath
    control: _ConfigPath | None = None
    selection: EditSelection = "all"
    lean_options: tuple[str, ...] = ()
    guided: bool = False


def _directory_name(name: str) -> str:
    if name in (".", "..") or "/" in name or "\0" in name:
        raise ValueError(f"agent name {name!r} cannot name a directory")
    return name


class ProtectionTable(_Model):
    """A protection spec (`refuto protection`) the audit checks against the project's own build, in the subject whose
    declaration its `[background] binding` names; its `[reference] claim` names the claim its verdicts belong to."""

    spec: _ConfigPath

    @model_validator(mode="after")
    def _names_binding_and_claim(self) -> ProtectionTable:
        try:
            spec = statement_protect.load_spec(self.spec)
        except (OSError, statement_protect.ProtectionError) as error:
            raise ValueError(f"[[protection]] {self.spec}: {error}") from error
        if spec.background.binding is None or spec.reference.claim is None:
            raise ValueError(f"[[protection]] {self.spec}: the spec must name [background] binding and "
                             f"[reference] claim")
        return self


class AgentEntry(AgentConfig):
    """One agent arm of an agent-mode audit: an `AgentConfig` whose `name` names its directory `agent-<name>/`."""

    name: Annotated[Nonempty, AfterValidator(_directory_name)]


class AuditConfig(_Model):
    project: ProjectTable = ProjectTable()
    subjects: SubjectsTable = SubjectsTable()
    audit: AuditTable = AuditTable()
    edits: tuple[EditsTable, ...] = ()
    search: SearchTable = SearchTable()
    planted: PlantedTable | None = None
    agents: tuple[AgentEntry, ...] = ()
    protection: tuple[ProtectionTable, ...] = ()
    # `[[guard_plan]]`: what a user supplies to the guard planner for one reading (checks/guard_plan.py), recorded
    # in the plan as supplied.
    guard_plan: tuple[Supplied, ...] = ()

    @field_validator("agents", mode="before")
    @classmethod
    def _toml_arrays(cls, agents: object) -> object:
        # Agent settings validate strictly, as in agent-search; only TOML arrays become the tuples they declare.
        if not isinstance(agents, list):
            return agents
        return [{key: tuple(value) if isinstance(value, list) else value for key, value in agent.items()}
                if isinstance(agent, dict) else agent for agent in agents]

    @field_validator("agents")
    @classmethod
    def _unique_names(cls, agents: tuple[AgentEntry, ...]) -> tuple[AgentEntry, ...]:
        repeated = sorted(name for name, count in Counter(agent.name for agent in agents).items() if count > 1)
        if repeated:
            raise ValueError(f"agent names must be unique: {', '.join(repeated)}")
        return agents

    @model_validator(mode="after")
    def _arms_need_agent_mode(self) -> AuditConfig:
        if self.audit.search == "agent" and not self.agents:
            raise ValueError('[audit] search = "agent" needs at least one [[agents]] entry')
        if self.audit.search == "mechanical" and self.agents:
            raise ValueError('[[agents]] run only in an agent-mode audit: set [audit] search = "agent"')
        if self.planted is not None and self.audit.theory != "module":
            raise ValueError("[planted] separates under the module theory only")
        if self.planted is not None and self.protection:
            raise ValueError("[[protection]] runs in a project audit, not in a planted one")
        if self.guard_plan and not self.audit.guard_planner:
            raise ValueError("[[guard_plan]] supplies input to the guard planner: set [audit] guard_planner = true")
        return self


class ConfigError(ValueError):
    """The audit config could not be read or is invalid."""


class PlantedConfigError(ConfigError):
    """A `[planted]` config given to a runner of ordinary project audits; `hint` names the command that takes it."""

    hint: str = "run `refuto audit DIR --config AUDIT.toml --run-dir OUT`, which takes a [planted] config"

    def __init__(self) -> None:
        super().__init__("[planted] is audited by `refuto audit`, not as an ordinary project test")


def load(path: Path, *, source: bytes | None = None) -> AuditConfig:
    """Read and validate `path`, resolving its file paths relative to its directory."""
    try:
        raw = path.read_bytes() if source is None else source
        return AuditConfig.model_validate(tomllib.loads(raw.decode()), context=path.parent)
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError, ValidationError) as error:
        raise ConfigError(f"{path}: {error}") from error


def with_theory(cfg: AuditConfig, theory: Theory | None) -> AuditConfig:
    """`cfg` with the theory a flag gives; None keeps the config's. A theory set both ways is a conflict, not an
    override."""
    if theory is None:
        return cfg
    if "theory" in cfg.audit.model_fields_set:
        raise ConfigError("--theory and [audit].theory are both set; keep one")
    if cfg.planted is not None and theory != "module":
        raise ConfigError("[planted] separates under the module theory only")
    return cfg.model_copy(update={"audit": cfg.audit.model_copy(update={"theory": theory})})
