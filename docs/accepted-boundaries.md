# Accepted boundaries

Behaviour that the checks deliberately do not cover, each with what stands in for a check. An entry
is removed when it is closed. Before relying on an entry, confirm that its compensation still exists.

## Buffer contents are not specified

No contract says which value `pop` returns or where `push` stores one, because contracts see a `Ring`
as its length (`impl Model for Ring` in `src/main.rt`).

- Compensation: `README.md`, "What is not proved"; the six `known limit:` entries in
  `tools/break_it.py`, which fail the check if the build stops accepting them.
- Decided by the owner on 2026-12-24: modelling the contents as a list is the second project.

## `main` could ignore the buffer and return its status directly

A contract on `main` constrains only the exit status.

- Compensation: the entries `main with one push removed`, `main without its pop` and
  `main sums other items` in `tools/break_it.py`.

## The break-it check cannot clean up after SIGKILL or a power cut

- Compensation: the docstring of `tools/break_it.py` gives the recovery command
  (`git checkout -- src/main.rt`, then build again).
