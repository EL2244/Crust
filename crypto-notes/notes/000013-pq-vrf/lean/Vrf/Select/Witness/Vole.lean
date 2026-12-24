import Vrf.Select.Statement.Select
import Vrf.Vole.Statement.Modes
/-! # The digest chain of VOLE in the head is a chain in the sense of the chain lemma

Digest 0 is the salt, 1 the first, 2 the second, then one for each further round, and the third digest is last. The last
calls are the challenges, and the two hashes of a counter form one cell. -/
noncomputable section
namespace Vrf.Select.Vole
open Classical Common Function Vrf.Qrom Vrf.Vole
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)}

/-- The place of the digest that a point gives. -/
def place : Pt R X → Option ℕ
  | .salt .. => some 0 | .first .. => some 1 | .second .. => some 2
  | .next k .. => if k.val < R.more then some (R.more + 2 - k) else none
  | .third .. => some (R.more + 3) | _ => none
/-- The place of the digest that a challenge reads, and 0 for other points. -/
def top : Pt R X → ℕ
  | .one _ => 1 | .ask k _ => R.more + 1 - k | .chi _ => R.more + 2 | .grind .. => R.more + 3 | _ => 0
def cell : Pt R X → Pt R X | .delta h i => .grind h i | z => z
abbrev Dig (X : Space (S := S)) {n : ℕ} : Fin n → Type | ⟨0, _⟩ => X.Salt | ⟨_ + 1, _⟩ => X.D
instance {n} : (i : Fin n) → Fintype (Dig X i) | ⟨0, _⟩ => X.finSalt | ⟨_ + 1, _⟩ => X.finD
instance {n} : (i : Fin n) → Nonempty (Dig X i) | ⟨0, _⟩ => X.neSalt | ⟨_ + 1, _⟩ => X.neD
def asSalt : (z : Pt R X) → z.Ans → X.Salt | .salt .., v => v | _, _ => Classical.arbitrary _
def asDigest : (z : Pt R X) → z.Ans → X.D
  | .first .., v | .second .., v | .next .., v | .third .., v => v | _, _ => Classical.arbitrary _
/-- The salt in the input of the first digest, and the digest in the input of a later call. -/
def saltIn : Pt R X → X.Salt | .first _ σ .. => σ | _ => Classical.arbitrary _
def digestIn : Pt R X → X.D
  | .second h .. | .next _ h _ | .third h .. | .one h | .ask _ h | .chi h | .grind h _ => h | _ => Classical.arbitrary _
def uses (salted : Prop) (k : Pt R X) (i : Fin (R.more + 4)) : Prop := i.val ≤ top k ∧ (salted ∨ i.val ≠ 0)
/-- The salt is one of the digests if salted holds. L says which answers are lucky. -/
def chain (salted : Prop) (L : Table (Pt.Ans (R := R) (X := X)) → (Fin (R.more + 4) → Pt R X) → Pt R X → Prop) :
    Select.Chain (Pt.Ans (R := R) (X := X)) (Pt R X) (J := R.more + 4) (Dig X) where
  cell := cell
  uses := uses salted
  kind z i := place z = some i.val
  digest | ⟨0, _⟩, z, v => asSalt z v | ⟨_ + 1, _⟩, z, v => asDigest z v
  want
    | ⟨0, _⟩, m, k => if 0 < top k then saltIn (m ⟨1, by omega⟩) else Classical.arbitrary _
    | ⟨j + 1, _⟩, m, k => if e : j + 1 < top k ∧ j + 2 < R.more + 4 then digestIn (m ⟨_, e.2⟩) else digestIn k
  lucky g m k := 0 < top k ∧ (∀ i, uses salted k i → place (m i) = some i.val) ∧ L g m k
instance (k : Pt R X) : Fintype {z // cell z = k} :=
  have : Finite {z // cell z = k} := Finite.of_injective (fun z => (z.1 matches .delta ..)) fun ⟨a, ha⟩ ⟨b, hb⟩ e => by
    have := ha.trans hb.symm
    refine Subtype.ext ?_
    cases a <;> cases b <;> first | exact this | (cases this; rfl) | simp at e
  Fintype.ofFinite _
variable {salted : Prop} {L : Table (Pt.Ans (R := R) (X := X)) → (Fin (R.more + 4) → Pt R X) → Pt R X → Prop}
instance (k) : Fintype ((chain salted L).Cell k) := inferInstanceAs (Fintype {z // cell z = k})
theorem apart : (chain salted L).Apart := fun _ _ _ a b => Fin.ext (Option.some.inj (a.symm.trans b))
/-- What is left to show of L: it reads the used points alone, and it is rare. -/
theorem ok {o : Pt R X → Bool} {ε : ℝ} (ho : ∀ z, (place z).isSome ∨ 0 < top z → o z)
    (used : ∀ g m m' k, (∀ l, uses salted k l → m l = m' l) → L g m k → L g m' k)
    (rare : ∀ g m k, mean (tables fun z : (chain salted L).Cell k => Pt.law z.1)
      (fun w => ind (L ((chain salted L).put g k w) m k)) ≤ .ofReal ε) : (chain salted L).Ok Pt.law o ε where
  counts z i e := by
    change place z = some i.val at e
    have c : cell z = z := by cases z <;> first | rfl | cases e
    refine ⟨by rw [show (chain salted L).cell z = z from c]; exact ho z (.inl (by simp [e])), ?_, fun z' e' => ?_⟩
    · obtain ⟨_ | i, _⟩ := i <;> cases z <;> simp only [place] at e <;>
        first | exact PMF.map_id _ | (split_ifs at e <;> simp at e <;> omega) | simp at e
    · change cell z' = cell z at e'
      rw [c] at e'
      cases z' <;> first | exact e' | (subst e'; cases e)
  later i m m' k e := by
    obtain ⟨_ | j, _⟩ := i <;> simp only [chain] <;> split_ifs with t
    · rw [e ⟨1, _⟩ ⟨t, .inr (by simp)⟩ (by simp [Fin.lt_def])]
    · rfl
    · rw [e ⟨_, t.2⟩ ⟨t.1, .inr (by simp)⟩ (by simp [Fin.lt_def])]
    · rfl
  used g m m' k e l := ⟨l.1, fun i u => e i u ▸ l.2.1 i u, used g m m' k e l.2.2⟩
  last g m k l := ⟨ho k (.inr l.1), fun i u e => by
    have a := l.2.1 i u; have t := l.1
    change cell (m i) = k at e
    subst e
    revert a t; cases m i <;> simp [place, top, cell]⟩
  rare g m k := (mean_ind_mono _ fun _ _ l => l.2.2).trans (rare g m k)

/-! ## The links, as the verifier's calls make them -/
theorem want_salt {m k b} (t : 0 < top k) : (chain salted L).want ⟨0, b⟩ m k = saltIn (m ⟨1, by omega⟩) := if_pos t
theorem want_inner {m k j c} (t : j + 1 < top k) (b : j + 2 < R.more + 4) :
    (chain salted L).want ⟨j + 1, c⟩ m k = digestIn (m ⟨_, b⟩) := dif_pos ⟨t, b⟩
theorem want_top {m k j c} (t : j + 1 = top k) : (chain salted L).want ⟨j + 1, c⟩ m k = digestIn k :=
  dif_neg fun e => e.1.ne t
theorem digest_salt (b z v) : (chain salted L).digest ⟨0, b⟩ z v = asSalt z v := rfl
theorem digest_succ (j b z v) : (chain salted L).digest ⟨j + 1, b⟩ z v = asDigest z v := rfl
/-- In the round with k rounds left, the challenge reads the digest before the one that the round gives. -/
theorem round_link (k : Fin (R.more + 1)) (hk : k.val < R.more) (h : X.D) (m : R.Msg) :
    place (.next k h m : Pt R X) = some (top (.ask k h : Pt R X) + 1) := by
  simp only [place, top, if_pos hk]; congr 1; omega
end Vrf.Select.Vole
