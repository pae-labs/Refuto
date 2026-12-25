/- Capture the kernel proof term of a mechanical-search candidate into `/job/proof.json`.
   The captured expression is verified in a separate, clean Lean process (`CandidateVerify.lean`).

   Nothing here is a security boundary. The candidate's own code runs in this process and can write
   `/job/proof.json` itself, print anything, or exit early; `#refuto_replay_end` only closes the block of
   commands the capture reads. The host reads the file as untrusted data, and the second process decides. -/
namespace Refuto.Replay
open Lean Elab Command

elab "#refuto_replay_capture " cand:ident cmds:command* "#refuto_replay_end" : command => do
  let base ← getEnv
  for cmd in cmds do
    elabCommand cmd
  let log := (← get).messages
  if log.hasErrors then
    throwError "refuto.replay: candidate elaboration logged errors"
  let env ← getEnv
  let candName := cand.getId
  let some (.thmInfo info) := env.toKernelEnv.find? candName |
    throwError "refuto.replay: candidate {candName} is not a kernel theorem"
  unless info.levelParams.isEmpty do
    throwError "refuto.replay: candidate {candName} has unexpected universe parameters"
  elabCommand (← `(#print axioms $cand))
  match Refuto.Checker.encode base env info.value with
  | .error detail => throwError "refuto.replay: cannot encode proof term: {detail}"
  | .ok expr => IO.FS.writeFile "/job/proof.json" expr.compress

end Refuto.Replay
