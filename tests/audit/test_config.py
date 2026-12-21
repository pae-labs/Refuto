from pathlib import Path

import pytest

from refuto.audit.config import AuditConfig, ConfigError, load, with_theory
from refuto.search.agent.adapters import DEFAULT_MODELS


def test_paths_are_relative_to_the_config_and_defaults_hold(tmp_path: Path) -> None:
    (tmp_path / "audit.toml").write_text('[subjects]\nreferences = "refs.json"\n[[edits]]\nsample = "../eth.toml"\n')
    cfg = load(tmp_path / "audit.toml")
    assert cfg.subjects.references == (tmp_path / "refs.json").resolve()
    assert cfg.edits[0].sample == (tmp_path / "../eth.toml").resolve()
    assert (cfg.audit.tier, cfg.subjects.comparator, cfg.planted) == ("full", ("comparator.json",), None)


@pytest.mark.parametrize(("text", "key"), [
    ('[[agent]]\nadapter = "codex"\n', "agent"),
    ('[audit]\ntier = "medium"\n', "audit.tier"),
    ("unknown = 1\n", "unknown"),
    ("[[edits]]\nsample = 'sample.toml'\nunknown = true\n", "edits.0.unknown"),
])
def test_unknown_or_invalid_settings_are_refused(tmp_path: Path, text: str, key: str) -> None:
    path = tmp_path / "audit.toml"
    path.write_text(text)
    with pytest.raises(ConfigError) as error:
        load(path)
    assert key in str(error.value)


@pytest.mark.parametrize(("key", "value"), [("batch", 0), ("heartbeats", 0), ("stall_after", -1)])
def test_search_settings_enforce_the_search_bounds(tmp_path: Path, key: str, value: int) -> None:
    path = tmp_path / "audit.toml"
    path.write_text(f"[search]\n{key} = {value}\n")
    with pytest.raises(ConfigError) as error:
        load(path)
    assert f"search.{key}" in str(error.value)


def test_zero_disables_the_search_stall_limit(tmp_path: Path) -> None:
    path = tmp_path / "audit.toml"
    path.write_text("[search]\nstall_after = 0\n")
    assert load(path).search.stall_after == 0


def test_malformed_toml_is_refused(tmp_path: Path) -> None:
    path = tmp_path / "audit.toml"
    path.write_text("[audit\n")
    with pytest.raises(ConfigError):
        load(path)


@pytest.mark.parametrize("failure", ["missing", "directory", "invalid_utf8"])
def test_unreadable_config_errors_name_the_path(tmp_path: Path, failure: str) -> None:
    path = tmp_path / "audit.toml"
    if failure == "directory":
        path.mkdir()
    elif failure == "invalid_utf8":
        path.write_bytes(b"\xff")
    with pytest.raises(ConfigError) as error:
        load(path)
    assert str(path) in str(error.value)


def test_planted_paths_are_relative_to_the_config(tmp_path: Path) -> None:
    path = tmp_path / "audit.toml"
    path.write_text('[planted]\nsample = "../sample.toml"\nreference = "R.lean"\ncontrol = "control.toml"\n')
    planted = load(path).planted
    assert planted is not None
    assert planted.sample == tmp_path.parent / "sample.toml"
    assert planted.reference == tmp_path / "R.lean"
    assert planted.control == tmp_path / "control.toml"


def load_text(tmp_path: Path, text: str) -> AuditConfig:
    path = tmp_path / "other.toml"
    path.write_text(text)
    return load(path)


_AGENT_MODE: str = '[audit]\nsearch = "agent"\n'


def test_agents_parse_with_defaults_and_survive_the_worker_plan(tmp_path: Path) -> None:
    cfg = load_text(tmp_path, _AGENT_MODE + '[[agents]]\nname = "codex"\nadapter = "codex"\nmax_checks_per_target = 7\n'
                    '[[agents]]\nname = "claude"\nadapter = "claude-code"\nmodel = "m"\n'
                    "max_seconds_per_target = 60\n")
    assert cfg.audit.search == "agent"
    codex, claude = cfg.agents
    assert (codex.name, codex.adapter, codex.model, codex.max_checks_per_target, codex.max_seconds_per_target) == (
        "codex", "codex", DEFAULT_MODELS["codex"], 7, 300)
    assert (claude.name, claude.model, claude.max_seconds_per_target) == ("claude", "m", 60)
    assert type(cfg).model_validate_json(cfg.model_dump_json()) == cfg


def test_supplied_guard_plan_input_needs_the_planner(tmp_path: Path) -> None:
    entry = ('[[guard_plan]]\ntheorem = "T"\nclaim = "c"\nalignment = ["p", "q"]\n'
             '[guard_plan.guard]\ndeclaration = "P"\nparameter = "p"\nreplacement = "reject"\n')
    cfg = load_text(tmp_path, "[audit]\nguard_planner = true\n" + entry)
    [supplied] = cfg.guard_plan
    assert (supplied.claim, supplied.alignment, supplied.guard and supplied.guard.replacement) == (
        "c", ["p", "q"], "reject")
    with pytest.raises(ConfigError, match="guard_planner = true"):
        load_text(tmp_path, entry)
    abstracted = load_text(tmp_path, '[audit]\nguard_planner = true\n[[guard_plan]]\ntheorem = "T"\nclaim = "c"\n'
                           '[guard_plan.abstraction]\nsymbol = "f"\ntype = "Int → Int"\noriginal = "id"\n'
                           'model = "fun _ => 0"\ntheorem = "True"\nreading = "True"\n')
    assert abstracted.guard_plan[0].abstraction is not None and abstracted.guard_plan[0].abstraction.proof is None


def test_no_agents_is_a_mechanical_audit(tmp_path: Path) -> None:
    cfg = load_text(tmp_path, "")
    assert (cfg.agents, cfg.audit.search) == ((), "mechanical")
    assert cfg == AuditConfig()


def test_agents_apply_to_a_planted_audit(tmp_path: Path) -> None:
    cfg = load_text(tmp_path, _AGENT_MODE + '[[agents]]\nname = "c"\nadapter = "codex"\n'
                    '[planted]\nsample = "s.toml"\nreference = "R.lean"\n')
    assert [agent.name for agent in cfg.agents] == ["c"]
    assert cfg.planted is not None and cfg.planted.sample == tmp_path / "s.toml"


@pytest.mark.parametrize(("text", "message"), [
    (_AGENT_MODE + '[[agents]]\nname = "a"\nadapter = "codex"\n[[agents]]\nname = "a"\nadapter = "claude-code"\n',
     "agent names must be unique: a"),
    (_AGENT_MODE + '[[agents]]\nadapter = "codex"\n', "agents.0.name"),
    (_AGENT_MODE + '[[agents]]\nname = "c"\n', "agents.0.adapter"),
    (_AGENT_MODE + '[[agents]]\nname = "c"\nadapter = "gpt"\n', "agents.0.adapter"),
    (_AGENT_MODE + '[[agents]]\nname = "c"\nadapter = "codex"\nmax_checks_per_target = 0\n', "max_checks_per_target"),
    (_AGENT_MODE + '[[agents]]\nname = "c"\nadapter = "codex"\nmax_checks_per_target = "7"\n', "max_checks_per_target"),
    (_AGENT_MODE + '[[agents]]\nname = "c"\nadapter = "codex"\nmax_seconds_per_target = true\n', "max_seconds_per_target"),
    (_AGENT_MODE + '[[agents]]\nname = "c"\nadapter = "codex"\nmodel = 3\n', "agents.0.model"),
    (_AGENT_MODE + '[[agents]]\nname = "c"\nadapter = "codex"\napi_key = "x"\n', "agents.0.api_key"),
    # The arm that resumed a mechanical search is gone.
    (_AGENT_MODE + '[[agents]]\nname = "c"\nadapter = "codex"\nafter = ["stalled"]\n', "agents.0.after"),
    ('[[agents]]\nname = "c"\nadapter = "codex"\n', 'set [audit] search = "agent"'),
    (_AGENT_MODE, "needs at least one [[agents]] entry"),
    ('[audit]\nsearch = "agents"\n', "audit.search"),
])
def test_invalid_agents_are_refused(tmp_path: Path, text: str, message: str) -> None:
    with pytest.raises(ConfigError) as error:
        load_text(tmp_path, text)
    assert message in str(error.value)


@pytest.mark.parametrize("name", ["", "  ", ".", "..", "a/b", "/", "a\\u0000b"])
def test_agent_names_must_name_a_directory(tmp_path: Path, name: str) -> None:
    with pytest.raises(ConfigError) as error:
        load_text(tmp_path, _AGENT_MODE + f'[[agents]]\nname = "{name}"\nadapter = "codex"\n')
    assert "agents.0.name" in str(error.value)


# --- [audit].theory (#235) ---


def test_the_theory_defaults_to_module_and_reads_from_toml(tmp_path: Path) -> None:
    assert load_text(tmp_path, "").audit.theory == "module"
    for theory in ("main", "interface", "module"):
        assert load_text(tmp_path, f'[audit]\ntheory = "{theory}"\n').audit.theory == theory


def test_an_unknown_theory_and_a_planted_theory_are_refused(tmp_path: Path) -> None:
    with pytest.raises(ConfigError, match="audit.theory"):
        load_text(tmp_path, '[audit]\ntheory = "file"\n')
    for name in ("sample.toml", "reference.lean"):
        (tmp_path / name).write_text("")
    planted = '[planted]\nsample = "sample.toml"\nreference = "reference.lean"\n'
    with pytest.raises(ConfigError, match="module theory only"):
        load_text(tmp_path, f'[audit]\ntheory = "main"\n{planted}')
    with pytest.raises(ConfigError, match="module theory only"):
        with_theory(load_text(tmp_path, planted), "main")


def test_a_theory_flag_sets_the_config_and_never_overrides_it(tmp_path: Path) -> None:
    cfg = load_text(tmp_path, "")
    assert with_theory(cfg, None) == cfg
    assert with_theory(cfg, "interface").audit.theory == "interface"
    with pytest.raises(ConfigError, match="both set"):
        with_theory(load_text(tmp_path, '[audit]\ntheory = "module"\n'), "main")
