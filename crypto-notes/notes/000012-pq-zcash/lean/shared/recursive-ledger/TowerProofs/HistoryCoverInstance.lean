import TowerProofs.ModelParameters
/-! A toy: a well-typed registry with a cover and a history, in which an item is vouched for through the history alone, or the cover alone. -/
namespace TowerProofs.HistoryCover
open BlakeCipher SlotProgramsModel ModelParams Classical

def fd (i : Fin 7) : Q × Q := (Q.of i, 0)
theorem fd_inj : Function.Injective fun i => (fd i).1 := fun i j e => Fin.ext (of_inj (by omega) (by omega) e)
noncomputable abbrev π : BlakeCipher.Par := par fd fd_inj
def own : Leaf.Dg := dg (fd 6).1 (fd 6).2
/-- a list of leaves, a cut, the top 2, two levels of cover over it, a step of history and the join of steps -/
def registry : Regy (Fin 7) := ⟨![.r1, .x 0, .y true 2 1 [1], .m 2, .m 3, .C 2, .B 5], ![1, 2, 3, 4, 5, 4, 5], fun _ => 1, fun _ => 1,
  ![.dig 0, .ct, .ct, .cov 2 [3], .cov 2 [4, 3], .step 2, .hist 2 own], {2}⟩
theorem typed (f) : registry.WT f ∧ registry.WS f := by
  fin_cases f <;> simp [Regy.WT, Regy.WS, Regy.shape, Regy.size, registry]
/-- the model's layout of calls; accepted statements enter as the predicate Nd -/
@[reducible] noncomputable def build (P : SealedCell.Par) : Build π 1024 Unit where
  N := nf fd fd_inj id Function.injective_id (fun _ _ => []) fun _ _ => .inl 0
  H := hp fd fd_inj fun _ => ⟨0, 0, 0, 0⟩
  c := cfg [] 2
  R := registry
  α := Unit
  W := Unit
  p _ := .rej
  st _ := []
  E _ _ _ := ()
  Valid _ _ _ := False
  gates _ _ := []
  L := ⟨Empty, Unit, Unit, Unit, Unit, ⟨Unit, fun _ _ _ _ _ => False, fun _ _ _ _ => False, fun _ _ _ _ _ _ => False, fun _ => id, fun _ => id, id, nofun, nofun, id, nofun⟩,
    nofun, nofun, nofun, nofun, nofun⟩
  lst := nofun
  V _ := True
  nfm _ _ _ _ := .ret default
  T _ := ⟨0, 0, 0, 0⟩
  Vf _ _ _ _ := True
  alg := 1
  depth := 48
  par _ := P
  D0 := ∅
theorem hJ : π.J + 1 ≤ 2 ^ 40 := by decide
variable (P : SealedCell.Par) (ω : (ideal π hJ).Ω)
theorem fits : Fit (build P).H (build P).c registry.auto :=
  ⟨⟨nm_ok _ _ (by omega), fun k => nm_ok _ _ (by rcases k with f | f | _ | _ <;> first | (fin_cases f <;> simp [Regy.shape, registry]) | simp)⟩, if_neg fun h => absurd h.1 (by show ¬ 64 ≤ "list".length; decide),
    nm_ok _ _ (by omega), fun k m => by obtain ⟨f, a, rfl⟩ := Finset.mem_image.1 m; cases Finset.mem_singleton.1 a; simp [Regy.st, Regy.top, Regy.size, registry]⟩
/-- on the calls of a cipher every message in the domain has a digest -/
theorem is_ex (d m) (h : (build P).H.dom (d, m)) : ∃ y, (build P).Is ((ideal π hJ).Gr ω) d m y :=
  ⟨cvD _, h, OP.runs_of_calls (enc π hJ ω) _ fun e m => by
    have : ∀ {α} (p : OP Rows.In Rows.Out α), ∀ e ∈ p.calls (enc π hJ ω), e.2 = enc π hJ ω e.1 := fun p => by
      induction p with
      | ret => nofun
      | ask x k ih => exact List.forall_mem_cons.2 ⟨rfl, ih _⟩
    obtain ⟨z, y⟩ := e; obtain rfl : y = enc π hJ ω z := this _ _ m; exact ⟨_, (ideal π hJ).gr_ans ω (.inl z), shows_fwd π hJ ω z⟩⟩
theorem dig_ex (t) (a : t < 65536) (m : List TowerField.K) (n) (l : m.length = 4 * (n + 1)) (b : n < 100) : ∃ y, (build P).Is ((ideal π hJ).Gr ω) (nm t) m y :=
  is_ex P ω _ _ (by simp only [HP.dom, dn_nm a]; omega)
/-- For every cipher and every item y of a block with words cm: if only an interval (x, e) of history that ends with the block is accepted,
or only a cover two levels above the block, then y is vouched for, though no leaf and no top is accepted. -/
theorem vouched (y cm x τ : Leaf.Dg) : let B := (ideal π hJ).Gr ω
    (∃ e d, let Nd := fun f S => f = 6 ∧ S = [own, x, e]
      (build P).VHist B Nd 2 x e ∧ (build P).VCov B Nd 2 [3] d ∧ (build P).Vouch B Nd (fun _ => False) y) ∧
    ∃ e d, let Nd := fun f S => f = 4 ∧ S = [e]
      (build P).VCov B Nd 2 [4, 3] e ∧ (build P).VCov B Nd 2 [3] d ∧ (build P).Vouch B Nd (fun _ => False) y := by
  intro B
  obtain ⟨h, h1⟩ := is_ex P ω "list" (flat [y]) (by simp only [HP.dom]; rw [show dn "list" = none by decide]; simp [flat_len])
  obtain ⟨g, h2⟩ := dig_ex P ω 768 (by omega) (h.l ++ cm.l ++ (flat [] ++ [])) 1 rfl (by omega)
  let p := dg ((build P).c.fp g [y]).re ((build P).c.fp g [y]).im
  obtain ⟨d, h3⟩ := dig_ex P ω 3 (by omega) (flat [g, cm, p]) 2 rfl (by omega)
  have v : ∀ Nd, (build P).VCov B Nd 2 [3] d → (build P).Vouch B Nd (fun _ => False) y := fun Nd c =>
    .block (κ := (2 : Fin 7)) (L := [y]) (kw := []) (Finset.mem_singleton_self _) (show 1 ≤ 2 ^ 24 by decide) h1 h2 (φD_dg _ _) (.inr ⟨3, d, c, h3⟩) (.head _)
  obtain ⟨s, h4⟩ := dig_ex P ω 1536 (by omega) (d.l ++ τ.l) 1 rfl (by omega)
  obtain ⟨e, h5⟩ := dig_ex P ω 1537 (by omega) (x.l ++ s.l) 1 rfl (by omega)
  obtain ⟨u, h6⟩ := dig_ex P ω 4 (by omega) (flat [d]) 0 rfl (by omega)
  refine ⟨⟨e, d, ?_⟩, u, d, ?_⟩ <;> intro Nd
  · have a : (build P).VHist B Nd 2 x e := .node (f := (6 : Fin 7)) (l := [(x, e)]) (x := (x, e)) rfl ⟨rfl, rfl⟩ (.head _)
    have c : (build P).VCov B Nd 2 [3] d := .hist a h5 h4
    exact ⟨a, c, v _ c⟩
  · have a : (build P).VCov B Nd 2 [4, 3] u := .node (f := (4 : Fin 7)) rfl ⟨rfl, rfl⟩ (.head _)
    have c : (build P).VCov B Nd 2 [3] d := .down a h6 (.head _)
    exact ⟨a, c, v _ c⟩
#print axioms typed
#print axioms fits
#print axioms vouched
end TowerProofs.HistoryCover
