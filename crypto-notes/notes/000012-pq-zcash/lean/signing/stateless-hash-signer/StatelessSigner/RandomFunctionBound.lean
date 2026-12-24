import StatelessSigner.PsiRuns
import StatelessSigner.BadEventChance
open Finset BigOperators Classical Function
namespace HashSigs.RandomFunctionGame
variable {t : Ty} {Q : ℕ} [Nonempty t.Out] (A : Abs t.Ad t.Sec t.Val t.Out) (mk : List t.Val → t.Msg)

theorem psi_inj {ω ω' : Om t Q} (g : Good A ω) (g' : Good A ω') (η : Hist t)
    (h : psi A mk η ω = psi A mk η ω') : ω = ω' := by
  have e1 : ω.seed = ω'.seed := (congrArg Om.seed h :)
  have e11 : ∀ u, (ω.k1 u, ω.k2 u, ω.p u) = (ω'.k1 u, ω'.k2 u, ω'.p u) := fun u => by
    rw [← w11 A mk g η, ← w11 A mk g' η, h, e1]
  have e2 : ω.k1 = ω'.k1 := funext fun u => congrArg (·.1) (e11 u)
  have e3 : ω.k2 = ω'.k2 := funext fun u => congrArg (·.2.1) (e11 u)
  have e4 : ω.p = ω'.p := funext fun u => congrArg (·.2.2) (e11 u)
  have e5 : ω.S = ω'.S := funext fun u => by rw [← wS A mk g η, ← wS A mk g' η, h]
  have e6 : ω.R = ω'.R := funext fun u => by rw [← wR A mk g η, ← wR A mk g' η, h]
  have e7 : ω.V = ω'.V := funext fun u => by rw [← wV A mk g η, ← wV A mk g' η, h]
  have nd : ∀ u, (lst η u).Nodup := by
    intro u
    clear * -
    fun_induction lst η u with
    | case1 => simp
    | case2 => apply ins_nodup; assumption
    | case3 => assumption
    | case4 => assumption
  have ept : ptH A mk ω = ptH A mk ω' := by funext i; simp only [ptH, e4, e5, e7]
  have er : listedAt A ω η = listedAt A ω' η := by funext i x; simp only [listedAt, e4, e7]
  have h8e : h8 A ω η = h8 A ω' η := congrArg Om.H8 h
  have hL := congrArg Om.L h
  refine Om.ext e1 ?_ ?_ ?_ ?_ ?_ e2 e3 e4 e5 e6 e7 ?_
  · have a := congrArg Om.B11 h
    simp only [psi, ← e1] at a
    refine ovr_bg a ?_
    rintro u _ rfl
    have a1 := congrFun (congrArg Om.k1 h) u
    have a2 := congrFun (congrArg Om.k2 h) u
    have a3 := congrFun (congrArg Om.p h) u
    simp only [psi, ← e1] at a1 a2 a3
    exact Prod.ext a1 (Prod.ext a2 a3)
  · have a := congrArg Om.B9 h
    simp only [psi, ← e2] at a
    refine ovr_bg a ?_
    rintro u _ rfl
    simpa only [psi, ← e2] using congrFun (congrArg Om.S h) u
  · have a := congrArg Om.B12 h
    simp only [psi, ← e3] at a
    refine ovr_bg a ?_
    rintro u _ rfl
    simpa only [psi, ← e3] using congrFun (congrArg Om.R h) u
  · have a := congrArg Om.H h
    simp only [psi, ← ept] at a
    refine ovr_bg a ?_
    rintro i _ rfl
    simpa only [psi, ← ept] using congrFun (congrFun (congrArg Om.V h) i.1) i.2
  · simp only [h8, ← er] at h8e
    refine ovr_bg h8e ?_
    rintro i x ⟨a, b, c⟩
    have := congrFun (congrFun hL i.1) i.2
    simpa only [psi, a, ← e4, ← e7, b, c] using this
  · funext u j
    have := congrFun (congrFun hL u) j
    cases k : (lst η u)[j.1]? with
    | none => simpa only [psi, k] using this
    | some y =>
      have r : listedAt A ω η (u, j) (ω.p u, y.1, ω.V u A.top, y.2) := ⟨k, rfl, rfl⟩
      exact (h8_at A ω g.2.2.2.1 nd r).symm.trans
        ((congrFun h8e _).trans (h8_at A ω' g'.2.2.2.1 nd (er ▸ r)))



variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
noncomputable def eps1 (t : Ty) [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.O] [Fintype t.R] : ℝ :=
  max (crd t.O / crd t.R) (max (crd t.U / crd t.Seed) (crd t.U / crd t.K))
noncomputable def eps2 (δ : ℝ) (L : t.U → Fin Q → t.Out) : ℝ :=
  max (max (2 / crd t.Val) (max δ (crd t.U / crd t.Out))) (⨆ u, A.cov (L u))


end HashSigs.RandomFunctionGame
