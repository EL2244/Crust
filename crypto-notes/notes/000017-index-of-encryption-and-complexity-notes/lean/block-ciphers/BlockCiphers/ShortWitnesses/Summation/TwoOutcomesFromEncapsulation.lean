import BlockCiphers.ShortWitnesses.Summation.HiddenPointSizeBounds
import Foundations.Circuit.Degree

/-! Builds a two-outcome ciphertext (`Hid.lock`) from two strings in random order, one under each claim about a bit
of a polynomial's value at a partly hidden point. If the encapsulation is secure, then the ciphertext is
indistinguishable from a simulation given only the message for the true claim (`Hid.Secure.lock`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

open Finset

variable {lam s h d D : ℕ} {δ : ℝ} {K : BinField h} {σ ρ : Type} [Finite σ] [Finite ρ] {A : Str}

namespace Hid

variable (H : Hid lam K σ ρ Unit (.of (A × Key lam)))

/-- The lock, in which an additional two-sided coordinate chooses the component. -/
noncomputable def lock : LockSig lam (K.pts (σ ⊕ ρ)) K.str A where
  T := .of (F2 → H.T × A × Key lam)
  Env := .of (Empty → F2)
  X := ⟨Option H.X.X, fun o => o.elim False H.X.one⟩
  Q := { Q := H.Q, src := fun q b => some (some (H.src q () b)), two := by rintro q b _ ⟨⟩; exact H.two q () b }
  op p :=
    let c := p.2.1 (p.2.2.1 none)
    let m := H.op (c.1, fun a => p.2.2.1 (some a), p.2.2.2)
    ((c.2 + m.1).1, fun o => o.elim (c.2 + m.1).2 m.2)

/-- The string of the lock, whose component c is made under the claim c + π. -/
noncomputable def lockMake (P : (σ ⊕ ρ → K) → K) (ω : F2 × (F2 → H.Ω)) (j : ρ → K) (a : F2 → A)
    (Y : H.lock.X.Mat lam) (y : σ → K) : H.lock.T := fun c =>
  H.make (ω.2 c) P ⟨fun _ => 1, fun _ u => u⟩ j (c + ω.1) (fun x => Y (some x)) y + (0, a (c + ω.1), Y none c)

theorem hasSides_lock {k : Sides} (h : H.X.HasSides k) : H.lock.X.HasSides k :=
  fun o => o.casesOn False.elim h

theorem isAffine_lockMake (P : (σ ⊕ ρ → K) → K) (ω : F2 × (F2 → H.Ω)) (j : ρ → K) (a : F2 → A)
    (Y : H.lock.X.Mat lam) : IsAffine (H.lockMake P ω j a Y) :=
  .pi fun _ => .add (H.affine _ _ _ _ _ _) (.const _)

theorem op_lock {T : F2 → H.T × A × Key lam} {x : Option H.X.X → F2} {v : H.Q → K} {t : H.T} {m : A × Key lam} {a : A}
    {z : Option H.X.X → Key lam} (hT : T (x none) = (t, m + (a, z none)))
    (e : H.op (t, fun a => x (some a), v) = (m, fun a => z (some a))) : H.lock.op (0, T, x, v) = (a, z) := by
  simp only [lock, hT, e, add_right_comm m, LinearBits.add_self, zero_add]
  exact congrArg (a, ·) (funext fun o => by cases o <;> rfl)

theorem Secure.lock {φ : K →+ F2} (hH : H.Secure φ D D s δ) {P : (σ ⊕ ρ → K) → K} (hP : DegLT P D) (y : σ → K) :
    ∃ I : H.lock.Ideal P 0, ∀ j a Y,
      (law fun ω => H.lockMake P ω j a Y y) ≈[s, 2 * δ] law (I.run (a (φ (P (Sum.elim y j)))) Y) := by
  have val (u : ρ → K) : Comb.eval ⟨fun _ : Unit => 1, fun _ u => u⟩ P y u = P (Sum.elim y u) := by simp [Comb.eval]
  obtain ⟨S, hS⟩ := hH P (fun v => hP.comp fun i => i.casesOn .var fun _ => .const _) ⟨fun _ => 1, fun _ u => u⟩ y
    (funext val ▸ hP.comp fun i => i.casesOn (fun _ => .const _) .var)
  -- the first coin names the component with the true claim
  refine ⟨{ Ω := F2 × (F2 → H.Ξ × H.T × A × Key lam)
            wit p o := o.elim p.1 (S.wit (p.2 p.1).1)
            sim p v c := if c = p.1 then (S.sim (p.2 c).1 fun x => v.2 (some x), S.mask (p.2 c).1 + (v.1, v.2 none))
              else (p.2 c).2
            shift p := .pi fun c => .ite _ (.prodMk ((S.shift _).comp (by fun_prop)) (by fun_prop)) (.const _)
            opens p a Y := ?_ }, fun j a Y => ?_⟩
  · refine H.op_lock (ite_eq_left rfl) (.trans ?_ (S.opens (p.2 p.1).1 fun x => Y (some x)))
    exact congrArg (fun v => H.op (_, _, v)) (funext fun q => by simp; rfl)
  · set β := φ (P (Sum.elim y j)) with hβ
    rw [← law_comp_fst fun _ => law_add_right β]
    refine Indist.law_prod fun π => ?_
    have := Indist.pi fun c => (hS j (c + (π + β)) fun x => Y (some x)).pick (a (c + (π + β)), Y none c)
    refine (this.trans (.of_eq (law_congr fun p => funext fun c => ?_))).mono le_rfl (by simp)
    have iff : c + (π + β) = β ↔ c = π := (by decide : ∀ c π β : F2, c + (π + β) = β ↔ c = π) _ _ _
    simp only [LockSig.Ideal.run, Kem.Sim.pick, val, ← hβ, iff]
    split_ifs with hc
    · have sel : H.lock.X.sel Y (fun o => o.elim π (S.wit (p π).1)) none = Y none π := ite_eq_right fun h => h.1
      rw [iff.2 hc, hc, sel]
      exact Prod.ext (add_zero _) rfl
    · rfl

theorem lock_small {S g C S' : ℕ} (hH : H.Small S g C) (hS : 8 * (S + h * g + len A + lam + 1) + C ≤ S') :
    H.lock.Small S' S' g := by
  obtain ⟨hT, hX, hQ, hop⟩ := hH
  refine ⟨?_, (len_fun.trans (by simp)).trans_le S'.zero_le, Fintype.card_option.trans_le (by omega), ?_, ?_, hQ⟩
  · refine len_fun.trans_le ?_
    simp only [ZMod.card, len_prod, len_fun, Fintype.card_fin, len_F2]
    omega
  · refine len_fun.trans_le ((Nat.mul_le_mul hQ K.len_eq.le).trans ?_)
    rw [mul_comm]
    omega
  · let In := (Empty → F2) × (F2 → H.T × A × Key lam) × (Option H.X.X → F2) × (H.Q → K)
    have pick := HasCirc.lookup (T := fun p : In => p.2.1) (a := fun p => p.2.2.1 none)
      (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))
    have run := hop.comp_proj
      (f := fun p : In × H.T × A × Key lam => (p.2.1, fun a => p.1.2.2.1 (some a), p.1.2.2.2)) (by unfold In; fun_prop)
    have unmask := HasCirc.add (f := fun p : (In × H.T × A × Key lam) × (A × Key lam) × (H.X.X → Key lam) => p.1.2.2)
      (g := fun p => p.2.1) (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))
    have out : IsProj fun p : (A × Key lam) × (H.X.X → Key lam) => (p.1.1, fun o : Option _ => o.elim p.1.2 p.2) :=
      .prodMk (by fun_prop) (.pi fun o => by cases o <;> simp only [Option.elim] <;> fun_prop)
    refine (pick.share (run.share (out.comp_circ (unmask.prodMk (IsProj.id.snd.snd.hasCirc (s := 0)))))).mono ?_
    simp only [ZMod.card, len_prod, len_fun, Fintype.card_fin, len_F2, mul_one]
    omega

/-- Lowest levels yield locks, with r instances at every level. -/
theorem Leaves.labels {r M t N S₀ g₀ S g : ℕ} {ε : ℝ} {φ : K →+ F2} {k : Sides}
    (leaves : Leaves lam σ ρ k φ s ε (N ^ h) S₀ g₀ t) (sec : Sec lam s ε M t) (pos : 1 ≤ h) (b : Bound r h N)
    (small : 1 / 2 ^ r ≤ ε) (word : (lam + 1) * (lam + 1) ≤ S₀) (one : 1 ≤ g₀) (le : g₀ ≤ S₀)
    (hg : N ^ (9 * h) * g₀ ≤ g)
    (hS : (len A + len (σ ⊕ ρ → K) + lam) ^ 12 * (N ^ (9 * h) * S₀) * t ≤ S) (hM : S ≤ M) :
    Labels k lam s ε K σ ρ A φ g S := by
  have nonneg := sec.nonneg
  have two := b.two_le
  have short : len (σ → K) ≤ len (σ ⊕ ρ → K) := by
    have := Fintype.ofFinite σ
    have := Fintype.ofFinite ρ
    simp [add_mul]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' pos
  have grow {k l : ℕ} (hkl : k ≤ l) {a a' : ℕ} (ha : a ≤ a') : N ^ k * a ≤ N ^ l * a' :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hkl) ha
  have twice {a a' c : ℕ} (hc : c ≤ N) (ha : a ≤ a') : c * (N ^ (8 * (i + 1)) * a) ≤ N ^ (9 * (i + 1)) * a' :=
    (Nat.mul_le_mul_right _ hc).trans (by rw [← mul_assoc, ← pow_succ']; exact grow (by omega) ha)
  generalize len (σ ⊕ ρ → K) = L at *
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = N ^ (9 * (i + 1)) * S₀ := ⟨_, rfl⟩
  have hN : N ≤ Z := by simpa [hZ] using grow (show 1 ≤ 9 * (i + 1) by omega) (one.trans le)
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = 8 * (Z + Z + len A + lam + 1) + (Z + 2 * N * (len A + lam)) * ((lam + 1) * t) :=
    ⟨_, rfl⟩
  have size : S₁ * (2 * L + 1) ≤ S := by
    obtain ⟨hA, hL, key, two, pos⟩ : len A ≤ len A + L + lam ∧ L ≤ len A + L + lam ∧ lam ≤ len A + L + lam ∧
      2 ≤ len A + L + lam ∧ 0 < Z := by have := sec.two_le; omega
    calc _ ≤ (8 * (Z + Z + len A + lam + 1) * t + (Z + 2 * N * (len A + lam)) * ((lam + 1) * t)) * (2 * L + 1) :=
          hS₁ ▸ Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ sec.one_le) _)
      _ = (8 * (Z + Z + len A + lam + 1) + (Z + 2 * N * (len A + lam)) * (lam + 1)) * (2 * L + 1) * t := by ring
      _ ≤ _ := le_trans (Nat.mul_le_mul_right t (by monomial_bound two)) (hZ ▸ hS)
  have size' : S₁ ≤ S := (Nat.le_mul_of_pos_right _ (by omega)).trans size
  have cost : t ≤ (lam + 1) * t := Nat.le_mul_of_pos_left _ lam.succ_pos
  have keys : len (Str.of (A × Key lam)) = len A + lam := by simp
  obtain ⟨H, hH, sides, secure⟩ := Leaves.exists_hid (t' := (lam + 1) * t)
    (fun J _ hJ => (leaves J hJ).imp fun _ h => ⟨h.1.mono le_rfl le_rfl (by gcongr), h.2⟩) sec cost
    (Nat.le_mul_of_pos_right _ sec.one_le) b small word one le i.lt_succ_self Unit (.of (A × Key lam)) (by simp)
    (by have := hZ ▸ grow (show 8 * (i + 1) ≤ 9 * (i + 1) by omega) (le_refl S₀); omega)
  have top := hZ ▸ grow (show 8 * i + 7 ≤ 9 * (i + 1) by omega) (le_refl S₀)
  have lock := H.lock_small (S' := S₁) (hH.mono top le_rfl (C' := (Z + 2 * N * (len A + lam)) * ((lam + 1) * t))
    (by rw [keys]; gcongr)) (by have := hZ ▸ twice b.bits le; omega)
  have hT := lock.len_T
  obtain ⟨ev, circ, all⟩ := exists_affine_eval (σ → K) H.lock.T
  have consts : len (Idx H.lock.T → Option (Idx (σ → K)) → F2) ≤ S := by
    simp only [len_fun, card_idx, Fintype.card_option, len_F2, mul_one]
    exact le_trans (by gcongr; omega) size
  have count := (twice two (le_refl g₀)).trans hg
  refine ⟨H.lock, 0, .of _, ev, lock.mono size' size' (by omega), H.hasSides_lock sides, consts,
    circ.mono (le_trans (by gcongr) size), fun P hP => ?_⟩
  choose cst hcst using fun ω j a Y => all _ (H.isAffine_lockMake P ω j a Y)
  refine ⟨_, inferInstance, inferInstance, cst, fun y => (secure.lock H hP y).imp fun I hI j a Y => ?_⟩
  simp only [hcst]
  refine (hI j a Y).mono le_rfl ?_
  rw [← mul_assoc]
  gcongr
  exact_mod_cast count

end Hid

end Pke.Kdm
