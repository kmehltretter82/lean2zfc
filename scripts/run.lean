import Lean2ZFC.Cli

-- Driver for `scripts/lean2zfc`; the arguments arrive in LEAN2ZFC_ARGS, separated by newlines.
#eval show IO Unit from do
  let args := ((← IO.getEnv "LEAN2ZFC_ARGS").getD "").splitOn "\n"
  let code ← Lean2ZFC.Cli.run (args.filter (· ≠ ""))
  if code ≠ 0 then throw (IO.userError s!"exit code {code}")
