import Vrf.Lattice.Proof.Secrecy.KeysLayer
/-! # Step 5 of Theorem 4 -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Vrf.Core Vrf.Streams Vrf.Lattice.Streams
open scoped ENNReal
namespace Keys
theorem twice {α β γ : Type} {p : PMF α} {l : PMF β} {l' : PMF γ} (f : α → β → α) (g : α → γ → α)
    (h : ∀ φ, mean p φ = mean l fun b => mean p fun a => φ (f a b)) (h' : ∀ φ, mean p φ = mean l' fun c => mean p fun a => φ (g a c))
    (φ : α → ℝ≥0∞) : mean p φ = mean l fun b => mean l' fun c => mean p fun a => φ (f (g a c) b) :=
  (h φ).trans (congrArg _ (funext fun _ => h' _))
section
variable {P : Params} (U K : Head P)
theorem mix0 : Head.mix (0 : Fin 6).val U K = ⟨K.K1, K.K2, K.K3, K.K4, K.K5, K.K6⟩ ∧ Head.mix ((0 : Fin 6).val + 1) U K = ⟨U.K1, K.K2, K.K3, K.K4, K.K5, K.K6⟩ := ⟨rfl, rfl⟩
theorem mix1 : Head.mix (1 : Fin 6).val U K = ⟨U.K1, K.K2, K.K3, K.K4, K.K5, K.K6⟩ ∧ Head.mix ((1 : Fin 6).val + 1) U K = ⟨U.K1, U.K2, K.K3, K.K4, K.K5, K.K6⟩ := ⟨rfl, rfl⟩
theorem mix2 : Head.mix (2 : Fin 6).val U K = ⟨U.K1, U.K2, K.K3, K.K4, K.K5, K.K6⟩ ∧ Head.mix ((2 : Fin 6).val + 1) U K = ⟨U.K1, U.K2, U.K3, K.K4, K.K5, K.K6⟩ := ⟨rfl, rfl⟩
theorem mix3 : Head.mix (3 : Fin 6).val U K = ⟨U.K1, U.K2, U.K3, K.K4, K.K5, K.K6⟩ ∧ Head.mix ((3 : Fin 6).val + 1) U K = ⟨U.K1, U.K2, U.K3, U.K4, K.K5, K.K6⟩ := ⟨rfl, rfl⟩
theorem mix4 : Head.mix (4 : Fin 6).val U K = ⟨U.K1, U.K2, U.K3, U.K4, K.K5, K.K6⟩ ∧ Head.mix ((4 : Fin 6).val + 1) U K = ⟨U.K1, U.K2, U.K3, U.K4, U.K5, K.K6⟩ := ⟨rfl, rfl⟩
theorem mix5 : Head.mix (5 : Fin 6).val U K = ⟨U.K1, U.K2, U.K3, U.K4, U.K5, K.K6⟩ ∧ Head.mix ((5 : Fin 6).val + 1) U K = ⟨U.K1, U.K2, U.K3, U.K4, U.K5, U.K6⟩ := ⟨rfl, rfl⟩
end
variable (P : Params) [NeZero P.q]
def lens1 : Lens P 0 P.L1.q P.L1.ℓ P.n1 P.n0 (fun S => P.L1.message S.s1) fun U t => { U with K1.t := t } where
  mat A := A.A1
  χ := (idealSecrets P).map (·.s0)
  upd S s e := { S with s0 := s, e1 := e }
  reads _ := rfl
  again φ := twice (fun (S : Secrets P) s => { S with s0 := s }) (fun (S : Secrets P) e => { S with e1 := e })
    (fun _ => by simp only [idealSecrets, mean_bind', mean_pure', mean_map, mean_const])
    (fun _ => by
      simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
      iterate 7 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
      exact congrArg _ (funext fun _ => mean_const _ _)) φ
  keeps _ _ _ := ⟨rfl, rfl⟩
  mix _ _ _ _ _ := by simp only [uniformHead, mean_bind', mean_pure', (mix0 _ _).1, (mix0 _ _).2, Head.make, Layer.make]
  fresh _ _ := by
    simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
    iterate 0 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
    exact congrArg _ (funext fun _ => mean_const _ _)
def lens2 : Lens P 1 P.L2.q P.L2.ℓ P.n2 P.n1 (fun S => P.L2.message S.s2) fun U t => { U with K2.t := t } where
  mat A := A.A2
  χ := vecLaw tern _
  upd S s e := { S with s1 := s, e2 := e }
  reads _ := rfl
  again φ := twice (fun (S : Secrets P) s => { S with s1 := s }) (fun (S : Secrets P) e => { S with e2 := e })
    (fun _ => by
      simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
      iterate 1 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
      exact congrArg _ (funext fun _ => mean_const _ _))
    (fun _ => by
      simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
      iterate 8 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
      exact congrArg _ (funext fun _ => mean_const _ _)) φ
  keeps _ _ _ := ⟨rfl, rfl⟩
  mix _ _ _ _ _ := by simp only [uniformHead, mean_bind', mean_pure', (mix1 _ _).1, (mix1 _ _).2, Head.make, Layer.make]
  fresh _ _ := by
    simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
    iterate 1 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
    exact congrArg _ (funext fun _ => mean_const _ _)
def lens3 : Lens P 2 P.q 4 P.n2 P.n2 (fun S => fanMessage P.Δ 1 4 S.s3) fun U t => { U with K3.t := t } where
  mat A := A.A3
  χ := vecLaw tern _
  upd S s e := { S with s2 := s, e3 := e }
  reads _ := rfl
  again φ := twice (fun (S : Secrets P) s => { S with s2 := s }) (fun (S : Secrets P) e => { S with e3 := e })
    (fun _ => by
      simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
      iterate 2 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
      exact congrArg _ (funext fun _ => mean_const _ _))
    (fun _ => by
      simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
      iterate 9 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
      exact congrArg _ (funext fun _ => mean_const _ _)) φ
  keeps _ _ _ := ⟨rfl, rfl⟩
  mix _ _ _ _ _ := by simp only [uniformHead, mean_bind', mean_pure', (mix2 _ _).1, (mix2 _ _).2, Head.make, Layer.make]
  fresh _ _ := by
    simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
    iterate 2 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
    exact congrArg _ (funext fun _ => mean_const _ _)
def lens4 : Lens P 3 P.q 4 P.n2 P.n2 (fun S => fanMessage P.Δ 4 4 S.s4) fun U t => { U with K4.t := t } where
  mat A := A.A4
  χ := vecLaw tern _
  upd S s e := { S with s3 := s, e4 := e }
  reads _ := rfl
  again φ := twice (fun (S : Secrets P) s => { S with s3 := s }) (fun (S : Secrets P) e => { S with e4 := e })
    (fun _ => by
      simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
      iterate 3 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
      exact congrArg _ (funext fun _ => mean_const _ _))
    (fun _ => by
      simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
      iterate 10 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
      exact congrArg _ (funext fun _ => mean_const _ _)) φ
  keeps _ _ _ := ⟨rfl, rfl⟩
  mix _ _ _ _ _ := by simp only [uniformHead, mean_bind', mean_pure', (mix3 _ _).1, (mix3 _ _).2, Head.make, Layer.make]
  fresh _ _ := by
    simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
    iterate 3 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
    exact congrArg _ (funext fun _ => mean_const _ _)
def lens5 : Lens P 4 P.q 4 P.n2 P.n2 (fun S => fanMessage P.Δ 16 4 S.s5) fun U t => { U with K5.t := t } where
  mat A := A.A5
  χ := vecLaw tern _
  upd S s e := { S with s4 := s, e5 := e }
  reads _ := rfl
  again φ := twice (fun (S : Secrets P) s => { S with s4 := s }) (fun (S : Secrets P) e => { S with e5 := e })
    (fun _ => by
      simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
      iterate 4 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
      exact congrArg _ (funext fun _ => mean_const _ _))
    (fun _ => by
      simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
      iterate 11 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
      exact congrArg _ (funext fun _ => mean_const _ _)) φ
  keeps _ _ _ := ⟨rfl, rfl⟩
  mix _ _ _ _ _ := by simp only [uniformHead, mean_bind', mean_pure', (mix4 _ _).1, (mix4 _ _).2, Head.make, Layer.make]
  fresh _ _ := by
    simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
    iterate 4 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
    exact congrArg _ (funext fun _ => mean_const _ _)
def lens6 : Lens P 5 P.q P.r6 P.n6 P.n2 (fun S => fanMessage P.Δ 64 P.r6 S.k) fun U t => { U with K6.t := t } where
  mat A := A.A6
  χ := vecLaw tern _
  upd S s e := { S with s5 := s, e6 := e }
  reads _ := rfl
  again φ := twice (fun (S : Secrets P) s => { S with s5 := s }) (fun (S : Secrets P) e => { S with e6 := e })
    (fun _ => by
      simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
      iterate 5 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
      exact congrArg _ (funext fun _ => mean_const _ _))
    (fun _ => by
      simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
      iterate 12 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
      exact congrArg _ (funext fun _ => mean_const _ _)) φ
  keeps _ _ _ := ⟨rfl, rfl⟩
  mix _ _ _ _ _ := by simp only [uniformHead, mean_bind', mean_pure', (mix5 _ _).1, (mix5 _ _).2, Head.make, Layer.make]
  fresh _ _ := by
    simp only [idealSecrets, uniformHead, mean_bind', mean_pure']; symm
    iterate 5 refine (mean_comm _ _ _).trans (congrArg _ (funext fun _ => ?_))
    exact congrArg _ (funext fun _ => mean_const _ _)
end Keys
open Keys in
theorem keys : Keys := fun P _ _ D _ _ _ _ ok _ => by
  have run (u) (hu : u ∈ uses P) : (runOut P.stream u.1 u.2.1 u.2.2).toReal ≤ 2⁻¹ ^ 3000 := by
    simpa using ENNReal.toReal_mono (by simp) (Main.sets.2 P ok.long u hu)
  have r1 := run (0, P.L1.q, 256 * P.n0 * P.n1 * P.L1.ℓ) (by simp [uses])
  have r2 := run (0, P.L2.q, 256 * P.n1 * P.n2 * P.L2.ℓ) (by simp [uses])
  have r3 := run (0, P.q, 256 * P.n2 * P.n2 * 4) (by simp [uses])
  have r6 := run (0, P.q, 256 * P.n2 * P.n6 * P.r6) (by simp [uses])
  have h1 : |hyb P D 0 - hyb P D 1| ≤ |mlwe (rom P) (weightVec P) (ternaryVec _ _) ((red1 P).run D)| +
      (runOut P.stream 0 P.L1.q (256 * P.n0 * P.n1 * P.L1.ℓ)).toReal := by
    have := step P D (lens1 P)
    rw [show (lens1 P).χ.map (modq _) = weightVec P from PMF.map_comp ..] at this
    exact this
  have h2 : |hyb P D 1 - hyb P D 2| ≤ |mlwe (rom P) (ternaryVec _ _) (ternaryVec _ _) ((red2 P).run D)| + _ := step P D (lens2 P)
  have h3 : |hyb P D 2 - hyb P D 3| ≤ |mlwe (rom P) (ternaryVec _ _) (ternaryVec _ _) ((red3 P).run D)| + _ := step P D (lens3 P)
  have h4 : |hyb P D 3 - hyb P D 4| ≤ |mlwe (rom P) (ternaryVec _ _) (ternaryVec _ _) ((red4 P).run D)| + _ := step P D (lens4 P)
  have h5 : |hyb P D 4 - hyb P D 5| ≤ |mlwe (rom P) (ternaryVec _ _) (ternaryVec _ _) ((red5 P).run D)| + _ := step P D (lens5 P)
  have h6 : |hyb P D 5 - hyb P D 6| ≤ |mlwe (rom P) (ternaryVec _ _) (ternaryVec _ _) ((red6 P).run D)| + _ := step P D (lens6 P)
  dsimp only at r1 r2 r3 r6 ⊢
  unfold keyTerms
  generalize (2⁻¹ : ℝ) ^ 3000 = ε at *
  rw [abs_le] at h1 h2 h3 h4 h5 h6 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
end Vrf.Lattice.Secrecy
