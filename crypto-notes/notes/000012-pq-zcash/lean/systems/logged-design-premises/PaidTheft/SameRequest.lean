import PayingToy.ChainLedgerSide
/-! The request that rebuilds the toy payment. Logging it adds no call to the finders' lists. -/
namespace PayingToy
open WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.Frame TapeTheorems
variable {L : Type} [Field L]
/-- A request on the payment's signed data; no pair with it in the log, under any word Y. -/
structure Ask {V : Side L} (D : Led V) where
  r : V.par.Req
  ok : r.Ok
  sd : r.sd = D.f.sd
  lg : D.lg = []
  wide0 : ∀ lg : Log V.par, (∀ z ∈ lg, z.2 = r) → NoColl (fun c => V.par.cut (V.par.h c)) (V.fm.only (View.all ⟨101, [], minted 0 D.mint, lg, D.claims ++ D.named, []⟩ []))
  short0 : ∀ lg : Log V.par, (∀ z ∈ lg, z.2 = r) → NoColl (fun c => V.par.bits (V.par.h c)) (V.fm.only (View.short ⟨101, [], minted 0 D.mint, lg, D.claims ++ D.named, []⟩))
  wide1 : ∀ lg : Log V.par, (∀ z ∈ lg, z.2 = r) → NoColl (fun c => V.par.cut (V.par.h c))
    (V.fm.only (View.all ⟨102, [(⟨101, D.f⟩, fun _ => D.q)], minted 0 D.mint, lg, D.claims ++ D.named, []⟩ [fun _ => (0, D.w)]))
  short1 : ∀ lg : Log V.par, (∀ z ∈ lg, z.2 = r) → NoColl (fun c => V.par.bits (V.par.h c))
    (V.fm.only (View.short ⟨102, [(⟨101, D.f⟩, fun _ => D.q)], minted 0 D.mint, lg, D.claims ++ D.named, []⟩))
variable (H : Str → Wd 64) (a : Lnk L)
noncomputable def rq : (par H a).Req := ⟨0, 2, 1, 0, (0, []), [[1], [2]], kd H a (yv H a), ⟨1, 1, fun _ => a.Fk a.z, fun _ => z64, z64, fun _ => none⟩,
  fun _ => num 32 8, fun _ => 12345, fun _ => 1, fun _ => 0, 60, 2, 200, fun i => if i = 0 then some (o0 H a (yv H a)) else none,
  fun i => if i = 0 then owc H a (yv H a) else if i = 1 then owp H a else z64, fun i => if i = 1 then 40 else 0, fun _ => some 0⟩
theorem rq_plan : (rq H a).plan 0 = plan H a (yv H a) := rfl
theorem rq_g : groups (rq H a).n = 1 := (rfl : groups 2 = 1)
theorem rq_as : (rq H a).as = as H a (yv H a) := by rw [Req.as, rq_g]; rfl
theorem rq_sd : (rq H a).sd = (f H a).sd := by
  have : (rq H a).out 0 1 = (op H a (yv H a)).cm := by rw [Req.out, rq_as, show 1 / 2 = 0 from rfl, show 1 % 2 = 1 from rfl]; rfl
  rw [Req.sd, rq_as, show List.range' 1 ((rq H a).n - 1) = [1] from rfl, List.map_singleton, this]; rfl
theorem rq_ok : (rq H a).Ok := by
  refine ⟨le_rfl, by show 2 < _; omega, by show 2 ≤ 60; omega, by show 60 < _; omega, by show 200 < _; omega, by show 0 < _; omega, fun i o e => ?_,
    fun i => by show (if i = 1 then 40 else 0) < _; split_ifs <;> omega, ⟨rfl, rfl⟩, fun g l => ?_, fun _ _ => by show 1 < _ ∧ 0 < _; omega⟩
  · change (if i = 0 then _ else _) = _ at e
    split_ifs at e with c
    cases e
    exact ⟨c ▸ two_pos, rfl, by show 100 < _ ∧ 0 < _; omega⟩
  · obtain rfl : g = 0 := Nat.lt_one_iff.1 (rq_g H a ▸ l)
    show ((12345 : ℕ) : ℤ) = (((12345 : ℕ) : ℤ) + (100 : ℕ) + (0 : ℕ) - (40 : ℕ) - (60 : ℕ) - 0) % 2 ^ 64
    norm_num
theorem rq_wide : (rq H a).wide ⊆ .vk (a.Fk a.z) :: wide H a (yv H a) := fun c m => by
  have : c ∈ (plan H a (yv H a)).calls := by simpa only [Req.wide, rq_g, List.range_one, List.flatMap_singleton, rq_plan] using m
  exact .tail _ (w0 (by simp only [wide0, List.mem_append, this, true_or, or_true]))
theorem rq_short : (rq H a).short ⊆ short H a (yv H a) := fun c m => by
  rw [Req.short, rq_sd, rq_g, List.range_one, List.map_singleton, rq_plan] at m
  refine s0 (.tail _ ?_)
  rw [show ff H a (yv H a) = f H a from rfl, ties]
  exact List.mem_append.2 ((List.mem_append.1 m).imp id fun m => by rw [List.mem_singleton.1 m]; exact .tail _ (.tail _ (.tail _ (.head _))))
variable {H a}
theorem all_lg (V : View (par H a)) (ws) (l : ∀ z ∈ V.lg, z.2 = rq H a) {C} (s : View.all {V with lg := []} ws ⊆ C) (t : (rq H a).wide ⊆ C) : V.all ws ⊆ C := by
  simp only [View.all, View.wide, View.ch, List.append_subset] at s ⊢
  refine ⟨⟨⟨⟨s.1.1.1.1, fun c m => ?_⟩, s.1.1.2⟩, s.1.2⟩, s.2⟩
  obtain ⟨z, u, v⟩ := List.mem_flatMap.1 m
  exact t (l z u ▸ v)
theorem short_lg (V : View (par H a)) (l : ∀ z ∈ V.lg, z.2 = rq H a) {C} (s : View.short {V with lg := []} ⊆ C) (t : (rq H a).short ⊆ C) : V.short ⊆ C := by
  simp only [View.short, List.append_subset] at s ⊢
  refine ⟨⟨s.1.1, fun c m => ?_⟩, s.2⟩
  obtain ⟨z, u, v⟩ := List.mem_flatMap.1 m
  exact t (l z u ▸ v)
noncomputable def ask (g : Good H a) (δ : ℕ) : Ask (led g δ) where
  r := rq H a
  ok := rq_ok H a
  sd := rq_sd H a
  lg := rfl
  wide0 _ l := g.cw (all_lg _ _ l (all_sub _ (.inr rfl) rfl rfl nil_sub rfl _ nofun) (rq_wide H a))
  short0 _ l := g.cs (short_lg _ l (short_sub _ (.inr rfl) rfl rfl nil_sub nofun) (rq_short H a))
  wide1 _ l := g.cw (all_lg _ _ l (all_sub _ (.inl rfl) rfl rfl nil_sub rfl _ (List.forall_mem_singleton.2 rfl)) (rq_wide H a))
  short1 _ l := g.cs (short_lg _ l (short_sub _ (.inl rfl) rfl rfl nil_sub (List.forall_mem_singleton.2 (by simp [led, q, qq]))) (rq_short H a))
end PayingToy
