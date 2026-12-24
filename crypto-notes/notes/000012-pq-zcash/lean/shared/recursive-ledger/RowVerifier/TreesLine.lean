import RowVerifier.StepsOnLine
import RowVerifier.ColumnValues
/-! Trees, and the whole line of row n. -/
set_option maxRecDepth 4000
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs TowerProofs.SqueezeOracle List
variable {ρ : Env} {L0 : Log TowerProofs.SqueezeOracle.In Cell}
theorem flat {α β} {f : α → List β} {n i} (h : i < n) : ∀ (l : List α) j, (∀ x ∈ l, (f x).length = n) → (l.flatMap f)[n * j + i]? = l[j]?.bind fun x => (f x)[i]?
  | [], _, _ => by simp
  | a :: l, 0, e => by rw [flatMap_cons, getElem?_append_left (by rw [e a (.head _)]; omega)]; simp
  | a :: l, j + 1, e => by rw [flatMap_cons, getElem?_append_right (by rw [e a (.head _), Nat.mul_succ]; omega), e a (.head _), show n * (j + 1) + i - n = n * j + i by rw [Nat.mul_succ]; omega, flat h l j fun x m => e x (.tail _ m)]; rfl
theorem flat_len {α β} {f : α → List β} {n} : ∀ l : List α, (∀ x ∈ l, (f x).length = n) → (l.flatMap f).length = l.length * n
  | [], _ => by simp
  | a :: l, e => by rw [flatMap_cons, length_append, e a (.head _), flat_len l fun x m => e x (.tail _ m), length_cons, Nat.succ_mul, add_comm]
theorem cut_w : ∀ f (v : List Tm) a b, (cut 8 f v)[a]? = some b → ∀ i < 8, w b i = w v (8 * a + i)
  | 0, _, _, _, h | _ + 1, [], _, _, h => by simp [cut] at h
  | f + 1, x :: l, 0, b, h => fun i o => by cases h; simp only [w, getD_eq_getElem?_getD, getElem?_take_of_lt o, Nat.mul_zero, Nat.zero_add]
  | f + 1, x :: l, a + 1, b, h => fun i o => by rw [cut_w f _ a b h i o]; simp only [w, getD_eq_getElem?_getD, getElem?_drop]; congr 2; omega
theorem pad_get (v) : ∀ i < 8, (pad ρ v)[i]? = some ((w v i).v ρ) := fun i l => by simp only [w_v]; interval_cases i <;> rfl
theorem pm_len (v) : (pm ρ v).length = nb v.length * 8 := by rw [pm, flat_len (n := 8) _ fun _ _ => rfl, cut_len _ _ le_rfl]
theorem pm_get (v i) : (pm ρ v).getD i 0 = (w v i).v ρ := by
  have l := Nat.mod_lt i (show 8 > 0 by omega)
  rw [← Nat.div_add_mod i 8, getD_eq_getElem?_getD, pm, flat l _ _ fun _ _ => rfl]
  cases h : (cut 8 v.length v)[i / 8]? with
  | some b => rw [Option.bind_some, pad_get _ _ l, cut_w _ _ _ _ h _ l]; rfl
  | none => rw [getElem?_eq_none_iff, cut_len _ _ le_rfl, nb] at h; rw [w, getD_eq_default _ _ (by omega)]; rfl
theorem dg_w {a b : List Tm} {o p} (h : ∀ i < 4, w a (o + i) = w b (p + i)) : dg (vl ρ a) o = dg (vl ρ b) p := by
  simp only [dg, ← w_v, h 1, h 2, h 3, show w a o = w b p from h 0 (by omega), Nat.reduceLT]
theorem w_mem {l : List Tm} {i} (h : i < l.length) : w l i ∈ l := by rw [w, getD_eq_getElem _ _ h]; exact getElem_mem h
theorem X_in {B l} (h : (X l).In ρ B) : ∀ t ∈ l, t.In ρ B := fun t m => by
  cases e : isC 0 t; swap; rw [isC_eq e]; exact ⟨trivial, nofun⟩
  have : t ∈ l.filter (!isC 0 ·) := mem_filter.2 ⟨m, by simp only [e]; rfl⟩
  unfold X at h; generalize filter _ l = q at h this; split at h; cases this; exact mem_singleton.1 this ▸ h; exact (in_ap.1 h).1 t this
theorem ab_hc {k c hi} : ∀ bs (s : St), bs ≠ [] → ∃ t a b, (absorb k c hi bs s).1 = hc t a b hi
  | [_], _, _ => ⟨_, _, _, rfl⟩
  | _ :: b :: l, _, _ => ab_hc (b :: l) _ (by simp)
theorem ab_drop {k c hi} : ∀ g bs (s : St), g < length bs → 4 ≤ s.1.length → ∃ u : St, absorb k c hi bs s = absorb k c hi (bs.drop g) u ∧ u.2 = s.2 + g ∧ 4 ≤ u.1.length
  | 0, _, s, _, h => ⟨s, rfl, rfl, h⟩
  | g + 1, [_], _, h, _ => by simp at h
  | g + 1, a :: b :: l, s, h, _ => have ⟨u, x, y, z⟩ := ab_drop g (b :: l) (_, s.2 + 1) (by simpa using h) (hc_len (TG k s.2 0) (s.1.take 4) a false); ⟨u, x, by rw [y]; dsimp only; omega, z⟩
theorem cut_ne {v : List Tm} (h : 0 < v.length) : cut 8 v.length v ≠ [] := by rw [← length_pos_iff, cut_len _ _ le_rfl, nb]; omega
theorem small {a : K} (h : a &&& 0xffffffff00000000 = 0) : a.toNat < 2 ^ 32 := Nat.lt_pow_two_of_testBit _ fun i l => by
  by_cases u : i < 64; swap; exact BitVec.getLsbD_of_ge a i (by omega)
  have := congrArg (·.getLsbD i) h
  have k : ∀ i < 64, 32 ≤ i → (0xffffffff00000000 : K).getLsbD i = true := by decide
  rw [BitVec.getLsbD_and, k i u l, Bool.and_true] at this; exact this.trans BitVec.getLsbD_zero
abbrev Ok (ρ : Env) (L0 : Log TowerProofs.SqueezeOracle.In Cell) (l : List Tm) : Prop := ∀ t ∈ l, t.v ρ = 0 ∧ t.In ρ (BL ρ L0)
theorem grd {k} : ∀ (l : List Msg) (s : St), (∀ m ∈ l, 0 < m.1.length) → Ok ρ L0 (ground l (run k s l)) → (∀ m ∈ l, 0 < m.1.length ∧ (m.2.1.v ρ).toNat < 2 ^ 32) ∧ (∀ o ∈ run k s l, Some ρ L0 o.1) ∧ (l ≠ [] → 4 ≤ s.1.length → Some ρ L0 s.1)
  | [], _, _, _ => by simp [run]
  | m :: l, s, p, h => by
    simp only [run_cons, ground, zip_cons_cons, flatMap_cons, cons_append, nil_append, forall_mem_cons, Ok, vAND] at *
    have u := grd l _ p.2 h.2.2
    have : Some ρ L0 _ := ⟨_, w_mem (i := 7) (by obtain ⟨_, _, _, e⟩ := ab_hc (k := k) (c := m.2.1) (hi := true) _ s (cut_ne p.1); rw [e]; simp [hc, outs, R]), (in_ap.1 h.2.1.2).1 _ (.head _)⟩
    exact ⟨⟨⟨p.1, small h.1.1⟩, u.1⟩, ⟨this, u.2.1⟩, fun _ q => take_some q (ab_back _ _ (cut_ne p.1) this).1⟩
theorem is_leaf {k n i} {z : TowerProofs.SqueezeOracle.In} (a : k = 2 ∨ k = 3) (b : n < 256 ∧ i < 2 ^ 32) (h : z.1.toNat = tg k n i) : Is z (tg k n i) := by
  have : kd z.1.toNat = k := by rw [h, kd_tg (by omega)]
  exact ⟨by rw [cl, if_neg (by omega), h], by omega⟩
theorem _root_.TowerProofs.SqueezeOracle.Ln.Tx.all {N : Ln} {L z} (h : N.Tx L0 L z) : ∀ u ∈ z :: L.map (·.1), ∃ i ≤ L.length, Is u (N.sc i) := by
  induction h with
  | start a => simpa using a
  | more _ _ a _ ih => exact forall_mem_cons.2 ⟨⟨_, le_rfl, a⟩, fun u m => have ⟨i, l, k⟩ := ih u m; ⟨i, l.trans (Nat.le_succ _), k⟩⟩
theorem sel (x : List K) (β : Bool) (h : x.getD 5 0 = RowChecker.bitK β) : (if β.toNat = 0 then dg x (if x.getD 5 0 = 1 then 10 else 6) else dg x (if x.getD 5 0 = 1 then 6 else 10)) = dg x 6 := by rw [h]; cases β <;> simp
theorem rt_hd (i l) : ∃ k n f r, rt i l = (tg k n (i / 2 ^ l), f) :: r ∧ (k = 2 ∧ n = 1 ∧ l = 0 ∨ k = 3 ∧ n = l) := by cases l; exacts [⟨2, 1, true, _, by simp [rt]; rfl, by simp⟩, ⟨3, _, _, _, rfl, .inr ⟨rfl, rfl⟩⟩]
variable {F : Type} [Field F] [CharP F 2] [Fintype F] (e : Emb F) {c : Par} {V : ℕ → ℕ → ℕ → Tm} (o : c.ok = true)
def cv20 (ρ : Env) (c : Par) (V : ℕ → ℕ → ℕ → Tm) (n j : ℕ) : List K := (dg (vl ρ (R 4 (V n 0))) 0).l ++ pad ρ ((col c V n j).take 8) ++ pad ρ ((col c V n j).drop 8)
theorem top_len (n b j) : (top c V n b j).length = 4 := by unfold top; cases c.s.d; rfl; rw [range_succ, foldl_append]; rfl
theorem zm {α β} (f : α → β) (l : List α) (n) : (l.zipIdx n).map (fun x => f x.1) = l.map f := by rw [← zipIdx_map_fst n l, map_map]; simp [Function.comp_def]
theorem R_len {α} (n) (f : ℕ → α) : (R n f).length = n := by simp [R]
theorem jl {x} (m : x ∈ c.ax.zipIdx) : ((range c.G).flatMap (amsg c V · x.2)).length = c.G * (2 * x.1.1) := by
  rw [flat_len (n := 2 * x.1.1), length_range]; intro g _; rw [amsg, R_len, getD_eq_getElem?_getD, mem_zipIdx_iff_getElem?.1 m]; rfl
theorem ax12 {x} (m : x ∈ c.ax) : x.1 = 1 ∨ x.1 = 2 := by simp only [Par.ax, mem_append, mem_cons, mem_replicate, not_mem_nil, or_false] at m; rcases m with ((m | m | m | m) | m) | m <;> simp [m]
theorem fr0 {x} (m : x ∈ c.fr) : 0 < x.1 := by simp only [Par.fr, mem_append, mem_cons, mem_replicate, not_mem_nil, or_false] at m; rcases m with (((m | m) | m) | m) | m | m <;> simp [m, Par.K1, SlotPrograms.Sh.K0]
theorem last_ne {α} {l : List α} (h : l ≠ []) (a b) : l.getLastD a = l.getLastD b := by cases l; exact (h rfl).elim; rw [getLastD_cons, getLastD_cons]
theorem run_len {k} (s l) : (run k s l).length = l.length := by simp [run]
theorem run4 {k} : ∀ (l : List Msg) s, (∀ m ∈ l, 0 < m.1.length) → 4 ≤ s.1.length → 4 ≤ ((run k s l).getLastD s).1.length
  | [], _, _, h => h
  | m :: l, s, p, _ => by
    rw [run_cons, getLastD_cons]; refine run4 l _ (fun x h => p x (.tail _ h)) ?_
    obtain ⟨_, _, _, e⟩ := ab_hc (k := k) (c := m.2.1) (hi := true) _ s (cut_ne (p m (.head _))); rw [e]; exact hc_len ..
abbrev Cw (ρ : Env) (o : St) (y : Cell) : Prop := vl ρ o.1 = ol y.1 ∧ Cv ρ o y
end CompiledCircuits.BlakeRowVerifier
