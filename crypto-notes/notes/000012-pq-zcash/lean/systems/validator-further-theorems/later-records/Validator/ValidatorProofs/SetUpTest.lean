import Validator.ValidatorProofs.Bind
import Validator.ValidatorProofs.DeferredIface
import Validator.ValidatorProofs.Sizes
import Validator.ValidatorProofs.Same
import Validator.ValidatorProofs.Few
/-! What the set-up test gives. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open SealFront SealLevels
attribute [local irreducible] CodeLoaders.tables Kit0.lib Kit0.tabB
def tyT (κ : Ty) : Tables := CodeLoaders.tables (ofS κ.2)
theorem mapI {α β : Type} {F : α × ℕ → Option β} {l : List α} {r} (h : l.zipIdx.mapM F = some r) {i a} (e : l[i]? = some a) (d) : F (a, i) = some (r.getD i d) := by
  have := mapO h
  obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have v : i < r.length := by rwa [← this.length_eq, List.length_zipIdx]
  rw [List.getD_eq_getElem _ _ v]
  simpa using this.get (by simpa) v
variable {c : Cfg} {g : Log} {f : Raws}
theorem ty_spec {b : Br0} {K} (p : c.pid.length = 31) (q : b.k.bd.length = 32) (o : c.Ok) (E : c.E < 2 ^ 32) (k : K < 1023) : let n := fun o => val (sl (b.tyS c K) o 4)
    (b.tyS c K).length = 84 ∧ (b.tyS c K).take 31 = c.pid ∧ n 68 = K ∧ n 72 = c.E ∧ n 76 = c.lag ∧ n 80 = c.life := by
  have l : (zf 32 c.pid ++ b.k.bd ++ le 4 2).length = 68 := by simp [zf_len (p.trans_le (by decide : 31 ≤ 32)), q]
  have d : ∀ i, (b.tyS c K).drop (68 + i) = _ := fun i => List.drop_drop.symm.trans (congrArg _ (List.drop_left' l))
  have e : ∀ (i x) (t : Str), (le 4 x ++ t).drop (4 + i) = t.drop i := fun i x t => List.drop_drop.symm.trans (congrArg _ (List.drop_left' (le_len _ _)))
  have v : ∀ {x} (t : Str), x < 2 ^ 32 → val (((le 4 x ++ t).drop 0).take 4) = x := fun t h => by
    rw [List.drop_zero, List.take_left' (le_len _ _), val_le]; exact Nat.mod_eq_of_lt h
  have := o.lag
  refine ⟨by rw [Br0.tyS, List.length_append, l]; simp, by simp only [Br0.tyS, zf, List.append_assoc]; exact List.take_left' p, ?_, ?_, ?_, ?_⟩ <;> simp only [sl]
  · rw [d 0, v _ (by omega)]
  · rw [d (4 + 0), e, v _ (by omega)]
  · rw [d (4 + (4 + 0)), e, e, v _ (by omega)]
  · rw [d (4 + (4 + (4 + 0))), e, e, e, ← (le 4 c.life).append_nil, v _ (by omega)]
theorem check_ok {D} (h : f.check c g = some D) {i b} (e : (f.b0 :: f.bs)[i]? = some b) : (b.k.Ok ∧ b.Ks.length = b.k.ns ∧ c.E < 2 ^ 32) ∧
    (∃ d : Lab, d.1 = b.fd ∧ Tm.Ev (gr g) (b.k.fdOf b.k.f0T) d) ∧ (ByteValidator.dig g 1 (role "ty a") (b.atS c) = some (b.k.aty, (D.getD i []).getD 0 []) ∧
      ∃ p a, gb g 3 (role "hm") (zf 32 c.pid) = some p ∧ g p.1 = some a ∧ a.out 144 0 = b.k.hm) ∧ ∀ s K, b.Ks[s]? = some K → (b.tyS c K).length = 84 →
      TyOf g (b.tyS c K, toS (b.k.tabB s)) (sl b.k.ty (32 * s) 32) ((D.getD i []).getD (s + 1) []) := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> [skip; cases h]
  have E := (‹_ ∧ _›).1
  have h := mapI h e []
  rw [Br0.check] at h
  split at h <;> [skip; cases h]
  obtain ⟨t, -⟩ := ‹(_ ∧ _ ∧ _) ∧ _›
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_, x, _, y, _, h1, _, h2, _, -, _, h3, h⟩ := h
  split at h <;> [skip; cases h]
  obtain ⟨rfl, h4, -, h5⟩ := ‹_ = Br0.fd _ ∧ _›
  obtain ⟨_, h, h6⟩ := Option.map_eq_some_iff.1 h
  rw [← h6]
  refine ⟨⟨t.1, t.2.1, E⟩, fd_ev x y, ⟨h5 ▸ h3, _, _, h1, h2, h4⟩, fun s K e l => ⟨l, ?_⟩⟩
  have h := mapI h e []
  simp only [Br0.tyOf, Option.bind_eq_some_iff] at h
  obtain ⟨u, p, v, q, h⟩ := h
  split at h <;> [skip; cases h]
  exact ⟨u.1, u.2, v.2, p, ‹v.1 = _› ▸ q, (Option.some.inj h).symm⟩
theorem kit_eq {i b} (e : (f.b0 :: f.bs)[i]? = some b) : f.load.kit i = b.files := by
  show ((f.b0 :: f.bs).map (·.files)).getD i _ = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, e]; rfl
theorem tb_eq {b : Br0} {s} (h : s < b.k.ns) (n : b.k.ns ≤ 2) (t) : (b.files.at s).tb = tyT (t, toS (b.k.tabB s)) := by
  rw [tyT, ofS_toS]
  show (if s = 0 then _ else if _ then _ else _) = _
  split
  · subst s; rfl
  · rw [if_pos (by omega), show s = 1 by omega]
theorem run_in {r bs R} (e : theU.run c f r g bs = some R) : ∃ D R0, f.check c g = some D ∧ theV.run c f.load r g bs = some R0 ∧ R = R0.wider D := by
  obtain ⟨D, x, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨R0, y, e⟩ := Option.map_eq_some_iff.1 e
  exact ⟨D, R0, x, y, e.symm⟩
theorem hm_eq {D} (h : f.check c g = some D) {i : ℕ} {b : Br0} (e : (f.b0 :: f.bs)[i]? = some b) : b.k.hm = f.b0.k.hm := by
  obtain ⟨_, _, a, d, u⟩ := (check_ok h e).2.2.1.2
  obtain ⟨_, _, a', d', u'⟩ := (check_ok h (i := 0) rfl).2.2.1.2
  cases a.symm.trans a'; cases d.symm.trans d'; exact u.symm.trans u'
theorem lib_eq (k : Kit0) : k.lib.ap.hm = k.hm ∧ k.lib.two = decide (k.ns = 2) := by unfold Kit0.lib; exact ⟨rfl, rfl⟩
theorem fewU : Few theU := Few.same (V' := theV) rfl rfl rfl rfl (few theM)
/-- The tests on net and records. -/
theorem roomy_ok {D} (h : f.check c g = some D) : (f.bs.length = c.brs.length ∧ f.sane c) ∧ ((f.whole ∧ ((c.b0 :: c.brs).map (·.bd)).Nodup) ∧ c.Sane ∧ capsOk c) ∧
    ∀ b ∈ c.b0 :: c.brs, ∃ e ∈ limL c f.load 172000 b, 32 ≤ e.n ∧ 2 ^ 16 ≤ e.bytes ∧ e.price = b.price ∧ e.K = b.K := by
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨-, -, a, b, d⟩, -⟩ := Option.ite_none_right_eq_some.1 h
  exact ⟨⟨a, b⟩, (Bool.and_eq_true_iff.1 d).imp of_decide_eq_true fun d b m =>
    ((Option.any_eq_true ..).1 (List.all_eq_true.1 d b m)).imp fun _ => .imp_right of_decide_eq_true⟩
end ByteValidator
