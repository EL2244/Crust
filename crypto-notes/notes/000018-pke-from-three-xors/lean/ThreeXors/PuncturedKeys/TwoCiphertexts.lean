import ThreeXors.PuncturedKeys.Simulations

/-! # The two ciphertexts of a capsule

The session key masks the message and authenticates the result. So for messages of one bit, just two ciphertexts with a
given capsule are accepted (`unwrap_eq`). If the session key is uniform, then the mask makes them interchangeable, and
the authenticator makes each unguessable from the other (`isIdeal_wrap`). -/

open scoped Classical

noncomputable section
namespace Pke.Cca

section Wrap
variable {K C T : Type} [Bits C] [Fintype T]

/-- With a uniform session key, the view is ideal. Flipping the mask exchanges the two ciphertexts, and to guess one
from the other is to forge an authenticator. -/
theorem isIdeal_wrap [Faithful C] (keys : K) (c : C) :
    IsIdeal (law fun k : Session C F2 T => (keys, wrap c k)) (1 / 2 ^ Fintype.card T) where
  interchangeable := by
    refine Eq.trans (law_congr fun k => ?_)
      (law_comp (law_add_left ((1, 0) : Session C F2 T)) fun k => (keys, wrap c k))
    exact Prod.ext rfl (funext fun m => by simp [View.swap, wrap, add_assoc])
  unguessable guess := by
    rw [pr_law, pr_unif_prod]
    refine Law.ex_le_const _ fun mask => ?_
    refine (Law.pr_mono _ fun k right => ?_).trans
      (pr_affineHash_forged (c, 0 + mask) fun u => guess keys ((c, 0 + mask), u))
    replace right : guess keys ((c, 0 + mask), affineHash k (c, 0 + mask)) =
      ((c, 1 + mask), affineHash k (c, 1 + mask)) := right
    simp only [right]
    exact ⟨fun same => one_ne_zero (add_right_cancel (congrArg Prod.snd same)), trivial⟩

/-- Decryption needs the session key of the capsule c only to recognize its two ciphertexts. -/
theorem unwrap_eq [DecidableEq C] [DecidableEq ((C × F2) × (T → F2))] {decap : C → F2 × Session C F2 T} {c : C}
    {k : Session C F2 T} (correct : decap c = (1, k)) (q : (C × F2) × (T → F2)) :
    unwrap (decap q.1.1) q =
      if q = wrap c k 0 then (1, 0) else if q = wrap c k 1 then (1, 1)
      else unwrap (if q.1.1 = c then 0 else decap q.1.1) q := by
  have opens (m : F2) : unwrap (decap (wrap c k m).1.1) (wrap c k m) = (1, m) := by
    simp [wrap, unwrap, correct, add_assoc, LinearBits.add_self]
  split_ifs with zero one same
  · exact zero ▸ opens 0
  · exact one ▸ opens 1
  · -- Any other ciphertext with this capsule has a wrong authenticator, and is rejected.
    have forged : affineHash k.2 q.1 ≠ q.2 := fun valid => by
      have honest : q = wrap c k (q.1.2 + k.1) := by
        simp only [wrap, LinearBits.add_add_cancel_right, ← same, valid]
      rcases F2.eq_zero_or_one (q.1.2 + k.1) with h | h
      exacts [zero (h ▸ honest), one (h ▸ honest)]
    simp [unwrap, same, correct, forged]
  · rfl

end Wrap

/-! ## Views on any spaces -/

variable {Ω PK R C A P : Type} [Bits Ω] [AddCommGroup Ω] [LinearBits Ω] [Finite Ω]
  [Bits R] [AddCommGroup R] [LinearBits R] [Finite R] [Bits A] [AddCommGroup A] [LinearBits A] [Finite A]
  [Bits P] [AddCommGroup P] [LinearBits P] [Bits PK] [Bits C] [DecidableEq C]
  {real : Ω × R → View (PK × P) C} {ideal : A → View (PK × P) C} {dec : P × C → F2 × F2} {w s : ℕ} {ε : ℝ}

/-- The two views and decryption with a punctured key have size w. -/
structure HaveSize (real : Ω × R → View (PK × P) C) (ideal : A → View (PK × P) C) (dec : P × C → F2 × F2) (w : ℕ) :
    Prop where
  lengths : len ((Ω × R) × A) + len P < w
  real : HasGates real w
  ideal : HasGates ideal w
  dec : HasGates dec w

/-- Numbering the bits of the coins and of the punctured key gives a simulation. -/
theorem HaveSize.exists_simulation (h : HaveSize real ideal dec w) :
    ∃ (σ : Simulation PK C) (f : PK × P → PK × V σ.keyLen), IsProj f ∧ σ.HasSize w ∧
      law σ.real = (law real).map (View.map f fun c => c) ∧ law σ.ideal = (law ideal).map (View.map f fun c => c) ∧
      σ.challengers = law fun x => play dec (real x) := by
  -- One string holds the coins of both views, and each view reads its own part.
  obtain ⟨coins, hcoins⟩ := exists_isRenaming ((Ω × R) × A)
  obtain ⟨key, hkey⟩ := exists_isRenaming P
  let f (k : PK × P) := (k.1, key k.2)
  have hf : IsProj f := IsProj.id.fst.prodMk (hkey.proj.comp IsProj.id.snd)
  have change : IsProj (View.map f fun c : C => c) := isProj_viewMap hf .id
  have first {β : Type} (X : Ω × R → β) : (law fun ω => X (coins.symm ω).1) = law X :=
    (law_equiv coins.symm fun p => X p.1).trans (law_fst X)
  have second {β : Type} (X : A → β) : (law fun ω => X (coins.symm ω).2) = law X :=
    (law_equiv coins.symm fun p => X p.2).trans (law_snd X)
  refine ⟨⟨len ((Ω × R) × A), len P, fun ω => View.map f (fun c => c) (real (coins.symm ω).1),
    fun ω => View.map f (fun c => c) (ideal (coins.symm ω).2), fun p => dec (key.symm p.1, p.2)⟩, f, hf,
    ⟨h.lengths, h.real.rewire hcoins.proj_symm.fst change, h.ideal.rewire hcoins.proj_symm.snd change,
      h.dec.rewire ((hkey.proj_symm.comp IsProj.id.fst).prodMk IsProj.id.snd) .id⟩,
    first fun x => View.map f (fun c => c) (real x), second fun x => View.map f (fun c => c) (ideal x), ?_⟩
  refine Eq.trans (law_congr fun ω => ?_) (first fun x => play dec (real x))
  simp only [play, View.map, f, Equiv.symm_apply_apply]

/-- A scheme has punctured keys if its challenger can almost always be played from a view that looks ideal. -/
theorem System.punctured_of_views {E : System Ω PK R F2 C} (size : HaveSize real ideal dec w)
    (plays : ((unif (Ω × R)).pr fun x => E.challenger x ≠ play dec (real x)) ≤ ε)
    (hidden : law real ≈[s * w, ε] law ideal) (isIdeal : IsIdeal (law ideal) ε) : E.Punctured s ε := by
  -- The same simulation serves every key.
  obtain ⟨σ, f, hf, size, hreal, hideal, challengers⟩ := size.exists_simulation
  have good : σ.Good s ε := by
    refine ⟨⟨w, size, ?_⟩, hideal ▸ isIdeal.map f (back := fun c => c) fun _ => rfl⟩
    rw [hreal, hideal]
    exact hidden.map_proj (isProj_viewMap hf .id)
  have never : ((unif Ω).pr fun _ => False) ≤ ε := le_of_eq_of_le (by simp [Law.pr]) ((Law.pr_nonneg _ _).trans plays)
  have close : Close ε (law E.challenger) ((unif Ω).bind fun _ => σ.challengers) := by
    rw [Law.bind_const, challengers]
    exact (Close.of_bad (unif (Ω × R)) fun x same => congrArg Law.pure (not_not.1 same)).mono plays
  exact ⟨fun _ => σ, (Law.pr_mono _ fun _ bad => bad good).trans never, close⟩

end Pke.Cca
