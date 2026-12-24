import Vrf.Symmetric.Proof.Naming
import Vrf.Vole.Proof.CompleteCipher
/-! # The same for AES trees -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Qrom Vole
open Common hiding beside right
open Quantum (Tabled)
variable {Q Q' G Z St α : Type} {RQ : Q → Type} {RQ' : Q' → Type} {RG : G → Type} {V : Z → Type}

section Cipher
variable {P : Cipher.Params}
def cipherSubjects : Subjects (Cipher.Pt.Ans (P := P)) P.St where
  get | .salt s => some s | _ => none
  put | .salt _, s => .salt s | z, _ => z
  back | .salt _, _ | .coins .., _ | .lane _, _ | .first .., _ | .second .., _ | .third .., _ | .delta .., _ => id
  get_put z s s' h := by cases z <;> simp_all
  put_put z s s' h := by cases z <;> simp_all
theorem cipherSubjects_law (z : Cipher.Pt P) (s) : (unif (cipherSubjects.put z s).Ans).map (cipherSubjects.back z s) = unif z.Ans := by
  cases z <;> exact PMF.map_id _
def salty : Cipher.Z P → Bool | .inl (.salt _) => true | _ => false
theorem quiet_aes256 (k x) : (Cipher.aes256 (P := P) k x).Calls salty 0 := .call_zero rfl _
theorem quiet_under (σ a x) : (Cipher.under (P := P) σ a x).Calls salty 0 := quiet_bind (quiet_aes256 ..) fun _ => .call_zero rfl _
theorem quiet_hash {z : Cipher.Pt P} (h : salty (.inl z) = false) : (Cipher.hash z).Calls salty 0 := .call_zero h _
theorem quiet_pure {β} (a : β) : (pure a : Prog _ (Cipher.V P) β).Calls salty 0 := trivial
theorem quiet_node (σ i n p s) : (Cipher.node P σ i n p s).Calls salty 0 := (quiet_under ..).map
theorem cipher_blind : Blind (Cipher.ops P) salty where
  nonce := quiet_pure _
  grow _ _ _ := quiet_allD fun _ => quiet_growTree (quiet_node _ _) ..
  reveal _ _ _ _ := (quiet_allD fun _ => quiet_reveal (quiet_node _ _) ..).map
  regrow _ _ _ := (quiet_allD fun _ => quiet_regrow (quiet_node _ _) ..).map
  leaf _ _ _ _ := by
    simp only [Cipher.ops]; unfold Cipher.leaf
    with_reducible exact quiet_bind (quiet_under ..) fun _ => quiet_bind (quiet_all fun _ => quiet_under ..) fun _ => quiet_pure _
  hash _ _ _ _ := by
    simp only [Cipher.ops]
    with_reducible exact quiet_bind (quiet_under ..) fun _ => quiet_bind (quiet_under ..) fun _ => quiet_pure _
  one _ := by
    simp only [Cipher.ops, Cipher.chain]
    with_reducible refine Prog.Calls.map ?_
    with_reducible exact quiet_all fun _ => quiet_aes256 ..
  second _ _ _ _ := quiet_hash rfl
  ask _ _ := quiet_pure _
  next _ _ _ := quiet_pure _
  chi h := quiet_all (f := fun k : Fin P.nh => P.toK <$> Cipher.aes256 h k) fun _ => (quiet_aes256 ..).map
  third _ _ _ := quiet_hash rfl
  last _ _ := by
    simp only [Cipher.ops, Cipher.chain]
    with_reducible refine quiet_bind (quiet_aes256 ..) fun _ => .ite (Prog.Calls.map (quiet_hash ?_)) (quiet_pure _)
    rfl
/-- Hosts that agree off the salts, where h at the salt of s is u at the salt of s'. -/
theorem cipher_sees {h u : (z : Cipher.Z P) → Prog Q RQ (Cipher.V P z)} (e : ∀ z, salty z = false → h z = u z) {s s'}
    (hs : P.shown s = P.shown s') (t : h (.inl (.salt s)) = u (.inl (.salt s'))) : Sees (Cipher.ops P) h u s s' := by
  refine ⟨fun _ => (via_call ..).trans (t.trans (via_call ..).symm), fun _ _ => ?_, fun _ _ _ => ?_⟩
  · simp only [Cipher.ops]
    with_reducible refine via_quiet (quiet_bind (quiet_hash ?_) fun _ => quiet_bind (quiet_all fun _ => quiet_aes256 ..) fun _ =>
      quiet_bind (quiet_all fun _ => quiet_aes256 ..) fun _ => quiet_pure _) e
    rfl
  · simp only [Cipher.ops, Cipher.chain]; rw [hs]
    with_reducible refine via_quiet (quiet_bind ?_ fun _ => ?_) e
    · with_reducible refine quiet_all fun _ => quiet_hash ?_
      rfl
    · exact quiet_hash rfl
/-- The hashes of the proof go last. -/
def hashLast : (c : G ⊕ Cipher.Z P) → Prog ((G ⊕ Cipher.Aes) ⊕ Cipher.Pt P) (Two (Two RG Cipher.AesAns) Cipher.Pt.Ans) (Two RG (Cipher.V P) c)
  | .inl g => call (R := Two (Two RG Cipher.AesAns) Cipher.Pt.Ans) (.inl (.inl g))
  | .inr (.inl z) => call (R := Two (Two RG Cipher.AesAns) Cipher.Pt.Ans) (.inr z)
  | .inr (.inr c) => call (R := Two (Two RG Cipher.AesAns) Cipher.Pt.Ans) (.inl (.inr c))
def hashBack : (c : (G ⊕ Cipher.Aes) ⊕ Cipher.Pt P) → Prog _ (Two RG (Cipher.V P)) (Two (Two RG Cipher.AesAns) Cipher.Pt.Ans c)
  | .inl (.inl g) => call (R := Two RG (Cipher.V P)) (.inl g)
  | .inr z => call (R := Two RG (Cipher.V P)) (.inr (.inl z))
  | .inl (.inr c) => call (R := Two RG (Cipher.V P)) (.inr (.inr c))
abbrev ciphers : Env Cipher.Aes Cipher.AesAns := beside (idealCipher Cipher.Blk Cipher.Blk) (idealCipher Cipher.Dg Cipher.Blk)
theorem via_hashLast (E : Env G RG) : Via (beside E (Cipher.ideal P)) (beside (beside E ciphers) (.random Cipher.ν)) hashLast :=
  ((Via.swap.onRight' E).trans Via.unassoc).congr fun c => by
    rcases c with g | z | c <;> simp only [Via.onRight, Proof.swap, Core.right, via_call] <;> rfl
theorem via_hashBack (E : Env G RG) : Via (beside (beside E ciphers) (.random Cipher.ν)) (beside E (Cipher.ideal P)) hashBack :=
  (via_hashLast E).back fun c => by rcases c with (g | c) | z <;> exact via_call ..
/-- The salts are read at the statements that σ gives. -/
def resalt (σ : P.St → Prog (G ⊕ Cipher.Aes) (Two RG Cipher.AesAns) P.St) :
    (c : G ⊕ Cipher.Z P) → Prog _ (Two RG (Cipher.V P)) (Two RG (Cipher.V P) c)
  | .inr (.inl (.salt s)) => do call (R := Two RG (Cipher.V P)) (.inr (.inl (.salt (← (σ s).via fun c => hashBack (.inl c)))))
  | c => call c
theorem via_resalt {E : Env G RG} (hE : Tabled (beside E ciphers) all) {σ : P.St → Prog _ (Two RG Cipher.AesAns) P.St}
    (n : ∀ s, NoDraw (σ s)) (inv : ∀ g, Involutive fun s => val g (σ s)) :
    Via (beside E (Cipher.ideal P)) (beside E (Cipher.ideal P)) (resalt σ) :=
  (((via_hashLast E).trans (cipherSubjects.via hE cipherSubjects_law n inv)).trans (via_hashBack E)).congr fun c => by
    rcases c with g | z | c
    · simp only [hashLast, via_call, hashBack]; rfl
    · cases z <;> simp only [hashLast, via_call, Subjects.relay, cipherSubjects, Option.elim, via_bind, id_map, left, via_via, hashBack, resalt]
    · simp only [hashLast, via_call, hashBack]; rfl
end Cipher
end Vrf.Symmetric
