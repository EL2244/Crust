import Lean
/-!
# Files that are read during elaboration

The commands that read assembly, C, Rust and jobs do it through `readSource`, which records the module, the path
(relative to the package), the size and a checksum.  `#sources` lists the records of all imported
modules, so that a script can compare them with the files.
-/
namespace Isa
open Lean Elab Command

structure Source where
  module : Name
  path : String
  size : Nat
  sum : Nat       -- the bytes as a big-endian number, modulo 2^55 - 55
  deriving Inhabited

initialize sourceExt : SimplePersistentEnvExtension Source (Array Source) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

def checksum (b : ByteArray) : Nat := (b.foldl (fun (h : UInt64) x => (h * 256 + x.toUInt64) % 36028797018963913) 0).toNat

def normalPath (l : List String) : String :=
  "/".intercalate (l.foldl (fun acc x =>
    if x == "." || x == "" then acc
    else if x == ".." && acc.head?.any (· != "..") then acc.tail else x :: acc) []).reverse

/-- Reads a file; the path is relative to the directory of the current source file. -/
def readSource {m : Type → Type} [Monad m] [MonadEnv m] [MonadLog m] [MonadLiftT IO m] (file : String) : m String := do
  let bytes ← IO.FS.readBinFile ((System.FilePath.mk (← getFileName)).parent.getD "." / file)
  let some text := String.fromUTF8? bytes | (throw (IO.userError s!"{file} is not UTF-8") : IO String)
  let module := (← getEnv).mainModule
  let path := if file.startsWith "/" then file else normalPath (module.getPrefix.components.map toString ++ file.splitOn "/")
  modifyEnv (sourceExt.addEntry · ⟨module, path, bytes.size, checksum bytes⟩)
  pure text

elab "#sources" : command => do
  logInfo ("\n".intercalate ((sourceExt.getState (← getEnv)).toList.map fun s =>
    s!"SOURCE {s.module} {s.path} {s.size} {s.sum}"))

end Isa
