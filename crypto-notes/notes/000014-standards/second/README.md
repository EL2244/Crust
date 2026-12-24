# Second texts

A second text is another transcription of a document. For a document `DOC`, say `Rfc9180`, this folder has the definitions in `lean/Standards/DOCSecond.lean`, with their own clause table, operations and vectors. Theorems under `theorems/` or beside the definitions, most of them in files `Agree.lean`, prove them equal to the first text on the inputs that both take. All documents have a second text or a proof of equality with an outside specification, but for RFC 4648.

This is evidence against slips and dropped steps. Against a misreading, which both texts can share, it is weak evidence, and some are [alike in form](../DOCUMENTS.md#texts-and-gaps). `../check.sh one DOC` checks the second text with the first, in a copy of the note with this folder laid over it. Large files of vectors are fetched [as for the first texts](../vectors/README.md).
