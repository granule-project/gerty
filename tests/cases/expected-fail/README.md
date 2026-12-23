# Expected failures (work in progress)

Files under `typing/` here are programs that we would like to type
check but which currently do not, usually because the underlying
theory is still being worked out. The test suite runs each of them as
a positive type-checking test that is *expected to fail*:

* while it fails, the suite still passes (tasty reports it as an
  expected failure), so CI stays green;
* if it starts type checking, the suite fails with an "unexpected
  success", as a prompt to move the file into `tests/cases/positive`.

Each file should start with a comment explaining why it is here.
