import Selection.Proof.Ratio.Uniform
import Selection.Proof.Ratio.Lazy
import Faest.Spec.IdealCipher
import Faest.Proof.LazyPerm
import Games.N000006.QForm
import Games.Layer.Keyed
/-! In notes 000006 and 000008 the ideal cipher and the random permutation are Mathlib's uniform laws on permutations. -/
open Sylvanite Faest Games.N000006 ENNReal
namespace Games.N000008
variable {κ n : ℕ} {α : Type}

theorem eq_uniform_map {A B : Type} [Fintype A] [Nonempty A] (p : PMF B) (f : A → B) (hf : f.Injective)
    (h0 : ∀ b, b ∉ Set.range f → p b = 0) (hc : ∀ a a', p (f a) = p (f a')) : p = (PMF.uniformOfFintype A).map f := by
  classical
  have one (a : A) : p (f a) = (Fintype.card A : ℝ≥0∞)⁻¹ := by
    have := p.tsum_coe
    rw [← hf.tsum_eq (fun b hb => by_contra fun h => hb (h0 b h)), tsum_fintype, Finset.sum_congr rfl fun a' _ => hc a' a,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at this
    exact ENNReal.eq_inv_of_mul_eq_one_left this
  ext b
  by_cases h : b ∈ Set.range f
  · obtain ⟨a, rfl⟩ := h
    rw [one, PMF.map_apply, tsum_eq_single a fun a' h => if_neg fun e => h (hf e).symm]; simp
  · rw [h0 b h, PMF.map_apply]; exact (ENNReal.tsum_eq_zero.2 fun a => if_neg fun e => h ⟨a, e.symm⟩).symm

theorem mass_eq (p : Prog Sig.empty α) (a : α) : ENNReal.ofReal (Selection.mass p a) = law p a := by
  classical
  rw [Selection.mass, expect_eq _ _ fun x => by split <;> norm_num, Ex, tsum_eq_single a] <;> simp +contextual

/-- A family of permutations with their inverses. -/
def ofPerms (π : BitVec κ → Equiv.Perm (BitVec n)) : Selection.Cipher κ n := ⟨fun k => π k, fun k => (π k).symm⟩

/-- The ideal cipher of note 000008 is a uniform family of permutations. -/
theorem cipher_eq : law (Selection.idealCipher κ n) = (idealCipher (BitVec κ) (BitVec n)).map ofPerms := by
  have valid (π : BitVec κ → Equiv.Perm (BitVec n)) : (ofPerms π).Valid := fun k x => by simp [ofPerms]
  refine eq_uniform_map _ _ (fun π π' e => funext fun k => Equiv.ext fun x => congrArg (·.enc k x) e) (fun E h => ?_) fun π π' => ?_
  · rw [← mass_eq, ofReal_eq_zero]
    exact_mod_cast not_lt.1 fun m => h (have v := (Selection.Ratio.cipherUniform κ n E E).1.2 m
      ⟨fun k => ⟨E.enc k, E.dec k, fun x => (v k x).1, fun x => (v k x).2⟩, rfl⟩)
  · rw [← mass_eq, ← mass_eq, (Selection.Ratio.cipherUniform κ n _ _).2 (valid π) (valid π')]

theorem shuffle_eq (l : List α) : Faest.shuffle l = Selection.shuffle l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Faest.shuffle, ih]; rfl

/-- So is that of note 000006. -/
theorem cipher_eq' : law (Faest.idealCipher κ n) =
    (idealCipher (BitVec κ) (BitVec n)).map fun π => ⟨fun k => π k, fun k => (π k).symm⟩ := by
  have : law (Faest.idealCipher κ n) = (law (Selection.idealCipher κ n)).map fun E => ⟨E.enc, E.dec⟩ := by
    simp only [Faest.idealCipher, Selection.idealCipher, shuffle_eq, bind, pure, law_bind, law_pure, PMF.map_bind, PMF.pure_map]
  rw [this, cipher_eq, PMF.map_comp]; rfl

/-! The lazily sampled permutation of note 000006 is the lazily sampled cipher of note 000008 with one key. -/
abbrev Blocks (n : ℕ) : Faest.Sig := ⟨BitVec n, fun _ => BitVec n⟩

def lazyG (x : BitVec n) (t : List (BitVec n × BitVec n)) : Prog Sig.empty (BitVec n × List (BitVec n × BitVec n)) :=
  (t.lookup x).elim ((permStep n (t.map (·.2))).bind fun y => .pure (y, (x, y) :: t)) fun y => .pure (y, t)

def oneKey : Selection.CipherIn (Blocks n) 0 n where
  asks x := some (.enc 0 x)
  block _ y := y
  fns E x := E.enc 0 x
  block_fns _ _ _ h := by cases h; rfl
  fns_congr _ _ _ h := Option.some.inj h

def calls (t : List (BitVec n × BitVec n)) : List (Selection.Call 0 n) := t.map fun p => ⟨0, p.1, p.2⟩

theorem known (x : BitVec n) (t : List (BitVec n × BitVec n)) : (calls t).findSome? (Selection.CipherQ.enc 0 x).known = t.lookup x := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rw [calls, List.map_cons, List.findSome?_cons, List.lookup, ← ih]
    by_cases e : p.1 = x
    · simp [Selection.CipherQ.known, e]
    · simp [Selection.CipherQ.known, e, beq_eq_false_iff_ne.2 (Ne.symm e), calls]

theorem lazily_eq (p : Prog (Blocks n) α) (t : List (BitVec n × BitVec n)) (h1 : (t.map (·.1)).Nodup) (h2 : (t.map (·.2)).Nodup) :
    oneKey.lazily p (calls t) = (p.simulate (S := (Blocks n)) lazyG t).bind fun r => .pure r.1 := by
  unfold Selection.CipherIn.lazily
  induction p generalizing t with
  | pure a => rfl
  | unif m k ih => exact congrArg (Prog.unif m) (funext fun i => ih i t h1 h2)
  | query x k ih =>
    simp only [bind, pure, Prog.simulate, oneKey, Selection.lazyCall, known, Prog.bind_assoc'] at ih ⊢
    cases hx : t.lookup x with
    | some y => rw [lazyG, hx]; exact ih y t h1 h2
    | none =>
      have hx' : x ∉ t.map (·.1) := by
        rw [List.lookup_eq_none_iff] at hx
        simpa using fun y h => by simpa using hx _ h
      have lt : t.length < 2 ^ n := by
        have := (List.nodup_cons.2 ⟨hx', h1⟩).length_le_card
        rw [Fintype.card_congr BitVec.equivFin.toEquiv] at this
        simpa using this
      have free : (((List.range (2 ^ n)).map (BitVec.ofNat n)).filter fun a => !(calls t).any ((Selection.CipherQ.enc 0 x).excludes · a)) =
          unusedG n (t.map (·.2)) := by
        refine List.filter_congr fun a _ => congrArg _ ?_
        rw [Bool.eq_iff_iff]; simp [calls, Selection.CipherQ.excludes]
      have len := length_unusedG h2
      have mem := @mem_unusedG n (t.map (·.2))
      rw [free, lazyG, hx, permStep, ← len]
      rw [List.length_map] at len
      generalize unusedG n (t.map (·.2)) = U at *
      refine congrArg (Prog.unif _) (funext fun i => ih _ ((x, _) :: t) (List.nodup_cons.2 ⟨hx', h1⟩) (List.nodup_cons.2 ⟨?_, h2⟩))
      have hi : i.val < U.length := by have := i.isLt; omega
      rw [List.getElem?_eq_getElem hi]
      exact mem.1 (List.getElem_mem hi)

/-- The mean over the cipher of a probability. -/
theorem icm_prob (P : Selection.Cipher κ n → Prog Sig.empty Bool) :
    (Selection.icm fun E => (P E).prob : ℝ) = (((idealCipher (BitVec κ) (BitVec n)).bind fun π => law (P (ofPerms π))) true).toReal := by
  have : (Selection.icm fun E => (P E).prob) = ((Selection.idealCipher κ n).bind P).prob := (Prog.expect_bind ..).symm
  rw [this, prob_eq, law_bind, cipher_eq, PMF.bind_map]; rfl

theorem expect_real (p : Prog Sig.empty α) (f : α → ℚ) : (p.expect f : ℝ) = ∑' a, (law p a).toReal * f a := (expect_law p f).1

theorem bind_toReal (p : PMF α) (g : α → PMF Bool) : ∑' a, (p a).toReal * (g a true).toReal = (p.bind g true).toReal := by
  rw [PMF.bind_apply, tsum_toReal_eq fun a => mul_ne_top (p.apply_ne_top a) (PMF.apply_ne_top _ _)]; simp only [toReal_mul]

theorem mean_map {β : Type} (p : PMF α) (f : α → β) (g : β → PMF Bool) :
    ∑' b, (p.map f b).toReal * (g b true).toReal = ∑' a, (p a).toReal * (g (f a) true).toReal := by
  rw [bind_toReal, bind_toReal, PMF.bind_map]; rfl

theorem lazyG_eq (B : Prog (Blocks n) Bool) :
    (((B.simulate (S := Blocks n) lazyG []).bind fun r => .pure r.1).prob : ℝ) = (prpIdeal (dice B) true).toReal := by
  have h := (Selection.Ratio.lazySampling (Blocks n) 0 n oneKey Bool B (fun b => if b then 1 else 0) [] rfl).2
  have one : Selection.pr (Selection.idealCipher 0 n) (·.Holds []) = 1 := by
    simp only [Selection.pr, Selection.Cipher.Holds, List.not_mem_nil, false_imp_iff, implies_true, if_true]; exact Prog.expect_const ..
  simp only [Selection.Cipher.Holds, List.not_mem_nil, false_imp_iff, implies_true, if_true] at h one
  rw [one, one_mul, show ([] : List (Selection.Call 0 n)) = calls [] from rfl, lazily_eq _ [] .nil .nil] at h
  refine (congrArg _ h.symm).trans ((icm_prob fun E => Selection.withFns (oneKey.fns E) B).trans ?_)
  rw [prpIdeal, ← uniform_map (fun π : BitVec 0 → Equiv.Perm (BitVec n) => π 0) ⟨fun π π' e => funext fun k => by rw [Subsingleton.elim k 0]; exact e, fun π => ⟨fun _ => π, rfl⟩⟩, PMF.bind_map]
  simp only [Selection.withFns, law_fixed]; rfl

/-- `prpIdeal` of note 000006 is the game against a uniform permutation. -/
theorem prpIdeal_eq (B : Prog PrpSig Bool) : (Faest.prpIdeal B : ℝ) = (prpIdeal (dice B) true).toReal := by
  have : lazyPerm = lazyG := funext₂ fun x t => by
    cases h : t.lookup x with
    | none => rw [lazyPerm_fresh h, lazyG, h, Option.elim]
    | some y => rw [lazyPerm_hit h, lazyG, h, Option.elim]
  rw [Faest.prpIdeal, this]; exact lazyG_eq B

/-- `prpReal` is the standard real game. -/
theorem prpReal_eq (C : Ctx) (B : Prog PrpSig Bool) : (C.prpReal B : ℝ) = (prfReal (PMF.uniformOfFintype C.Key) C.E (dice B) true).toReal := by
  rw [Ctx.prpReal, prob_eq, law_bind, law_bits]; simp only [law_fixed]; rfl

/-- `advOW` is the chance of finding a valid key for a generated public key. -/
theorem advOW_eq (C : Ctx) (I : PK C.P → Prog Sig.empty C.Key) :
    (C.advOW I : ℝ) = (hardRelation ((law C.keyGen).map Prod.swap) C.validKey (fun pk => law (I pk)) true).toReal := by
  rw [Ctx.advOW, prob_eq, hardRelation, PMF.bind_map]; simp only [bind, pure, law_bind]; rfl

end Games.N000008
