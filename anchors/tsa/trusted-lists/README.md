# EU trusted lists

Copies of the EU List of Trusted Lists and national trusted lists, exactly as published, committed by
`.github/workflows/trusted-lists.yml` (run by hand) into a folder per date, each with `SOURCES.txt` listing the URL and
SHA-256 of every file. They are what the qualified-time-stamp check (`tools/trusted-lists.mjs`, `docs/trusted-lists.md`)
checks against (rule 9). Never edit a file here: fetch a new snapshot instead.
