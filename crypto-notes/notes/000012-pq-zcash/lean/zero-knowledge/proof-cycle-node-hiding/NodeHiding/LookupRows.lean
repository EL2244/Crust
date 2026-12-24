import NodeHiding.GadgetPrograms
open Finset Classical
noncomputable section
namespace NodeHiding.GadgetLang
variable {K F : Type} [Field K] [Field F] [Algebra K F] (b : Module.Basis (Fin 3) K F)
local notation "ι" => algebraMap K F
theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} (h : (l.map Prod.fst).Nodup) {w} (m : w ∈ l) :
    l.lookup w.1 = some w.2 := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    obtain ⟨n, h⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp m with rfl | m
    · simp [List.lookup]
    · have : (w.1 == a.1) = false := by simpa using fun e : w.1 = a.1 => n (e ▸ List.mem_map_of_mem m)
      simp only [List.lookup, this, ih h m]
def ev (W : ℕ → ℕ → K) : (ℕ → ℕ → F) →ₗ[F] F where
  toFun V := ip V W
  map_add' _ _ := by simp only [ip, tot, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' _ _ := by simp only [ip, tot, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc, RingHom.id_apply]
theorem ev_ip (W : ℕ → ℕ → K) (V : ℕ → ℕ → F) : ev W V = ip V W := by
  simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
theorem ev_unit (W : ℕ → ℕ → K) {p : Pl} (h1 : p.1 < 4096) (h2 : p.2 < 256) : ev W (Text.unit p) = ι (W p.1 p.2) := by
  rw [ev_ip, ip, tot, sum_eq_single_of_mem p.1 (mem_range.mpr h1), sum_eq_single_of_mem p.2 (mem_range.mpr h2)]
  · rw [Text.unit, if_pos rfl, one_mul]
  · intro j _ n; rw [Text.unit, if_neg fun e => n (congrArg Prod.snd e), zero_mul]
  · exact fun u _ n => sum_eq_zero fun j _ => by rw [Text.unit, if_neg fun e => n (congrArg Prod.fst e), zero_mul]
attribute [local irreducible] ev
section
variable {M M' : Type} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M'] (e : M →ₗ[F] M') (un : Pl → M)
  (one : Pl) (f : ℕ → M) (g : Gd F)
theorem wire_map : e (g.wire b un one f) = g.wire b (fun p => e (un p)) one fun a => e (f a) := by
  cases g <;> simp [Gd.wire, el, map_list_sum, Function.comp_def]
theorem slot_map (s) : e (g.slot b un f s) = g.slot b (fun p => e (un p)) (fun a => e (f a)) s := by
  cases g <;> simp only [Gd.slot, tri, oct, el, apply_ite e, map_zero, map_sum, map_smul, map_sub]
end
theorem el_repr {un : Pl → F} {p : Fin 3 → Pl} {v : F} (h : ∀ i, un (p i) = ι (b.repr v i)) : el b un p = v := by
  conv_rhs => rw [← b.sum_repr v]
  exact sum_congr rfl fun i _ => by rw [h, Algebra.smul_def (b.repr v i), smul_eq_mul, mul_comm]

namespace Text
variable {b} {T : Text K F} {y : ℕ → Fin 3 → K} {S : Setup K F} {A B C} (h : T.G b y S A B C) (ps : T.Pass b y)
include h ps
theorem kept {w} (m : w ∈ T.writes b y) (c : T.carry w.1 → T.low w.2 = w.2) :
    T.fill (T.table b y) w.1.1 w.1.2 = w.2 ∧ ev (T.fill (T.table b y)) (unit w.1) = ι w.2 := by
  have t : T.table b y w.1.1 w.1.2 = w.2 := by rw [table, lookup_mem h.places.1 m]; rfl
  have k : T.fill (T.table b y) w.1.1 w.1.2 = w.2 := by
    rw [h.fillWrites ps w m, t]; split_ifs with d
    exacts [c d, rfl]
  have := h.places.2.2 w m; have := h.places.2.1
  exact ⟨k, by rw [ev_unit _ (by omega) (by omega), k]⟩
theorem wrote {n} (l : n < T.len) (nl : ∀ p, T.g n ≠ .lay p) : ∀ w ∈ (T.g n).writes b (y n) (T.vals b y n),
    ev (T.fill (T.table b y)) (unit w.1) = ι w.2 := fun w m =>
  (kept h ps (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨n, List.mem_range.2 l, m⟩)) ((h.carries ps).2 n l nl w m)).2
theorem inv (n : ℕ) (l : n ≤ T.len) : (fun a => ev (T.fill (T.table b y)) (T.forms b n a)) = T.vals b y n := by
  induction n with
  | zero => funext a; simp [forms, vals]
  | succ n ih =>
    funext a
    simp only [forms, vals]
    by_cases c : a = n
    swap; · simp only [Function.update_of_ne c]; exact congrFun (ih (by omega)) a
    subst c
    simp only [Function.update_self, wire_map, ih (by omega)]
    have o := (kept h ps List.mem_cons_self fun c => absurd c (h.carries ps).1).2
    have w := wrote h ps l
    have s := h.shortcuts a l
    simp only [map_one] at o
    generalize T.g a = g at w s
    cases g <;> simp only [Gd.wire, Gd.writes, List.forall_mem_ofFn_iff, List.forall_mem_singleton, o, smul_eq_mul, mul_one] at w ⊢
    case word => exact w nofun
    case bit => rw [w nofun, Gd.val, apply_ite ι, map_zero, map_one]
    case short => exact (s _ _ rfl).symm
    all_goals first | rfl | exact el_repr b (w nofun)
theorem rows {n} (l : n < T.len) : let w := fun s => ev (T.fill (T.table b y)) ((T.g n).slot b unit (T.forms b n) s)
    w 0 * w 1 = w 2 ∧ w 3 = 0 ∧ ∑ i ∈ range 8, w (16 + i) * w (24 + i) = w 8 := by
  simp only [slot_map, inv h ps n l.le]
  have w := wrote h ps l
  have p := ps n l
  have t := h.tieWords n l
  have q := h.bits n l
  generalize T.g n = g at w p t q
  cases g <;> simp only [Gd.writes, List.forall_mem_ofFn_iff, List.forall_mem_singleton] at w p <;>
    simp [Gd.slot, tri, oct, sum_range_succ]
  case mul => exact (el_repr b (un := fun p => ev (T.fill (T.table b y)) (unit p)) (w nofun)).symm
  case dot => rw [el_repr b (un := fun p => ev (T.fill (T.table b y)) (unit p)) (w nofun)]; simp [Gd.val, dots, sum_range_succ]
  case aMul => exact p
  case aDot => simpa [dots, sum_range_succ] using p
  case aZero => exact p
  case bit => rw [w nofun]; split_ifs <;> simp
  case isBit => rcases q _ rfl with e | e <;> simp [e]
  case tie => rw [w nofun, Function.invFun_eq (t _ _ rfl), sub_self]

theorem sat {x : Fin 8 → K} (pub : ∀ i : Fin 8, ((64, 168 + (i : ℕ)), x i) ∈ T.writes b y ∧ ¬ T.carry (64, 168 + i)) :
    Sat S (T.circ b A B C) x (T.fill (T.table b y)) := by
  have z : ∀ u j, T.used ≤ u ∨ 208 ≤ j → T.fill (T.table b y) u j = 0 := fun u j c => by
    rw [h.fillOutside u j c, table]
    rcases e : (T.writes b y).lookup (u, j) with _ | v
    · rfl
    · obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp e
      have := h.places.2.2 ((u, j), v) (by rw [e]; simp)
      simp only at this; omega
  have w : ∀ s r k, (if s < 3 then 0 else if s = 3 then 1 else 2) = k → ww (T.circ b A B C) (T.fill (T.table b y)) s r
      = if T.row k r < T.len then ev (T.fill (T.table b y)) ((T.g (T.row k r)).slot b unit (T.forms b (T.row k r)) s) else 0 := by
    rintro s r _ rfl
    rw [ww, ← ev_ip]
    simp only [circ, apply_ite (ev (T.fill (T.table b y))), map_zero]
  refine ⟨fun u j c => z u j (by have := h.places.2.1; omega), fun u _ i hi j hj => ?_, fun r _ => ?_, fun r _ => ?_, fun r _ => ?_,
    fun i => (kept h ps (pub i).1 fun c => absurd c (pub i).2).1⟩
  · by_cases c : u < T.used
    · refine h.blocks u c ((h.idleSelected u c).elim (fun ⟨n, l, e⟩ => ?_) id) i hi j hj
      have := ps n l
      rwa [e] at this
    · have : zb S (T.fill (T.table b y)) u = fun _ _ => 0 := by
        funext i j; simp [zb, z u j (.inl (by omega)), bit, nat]
      simp only [this, app, mul_zero, sum_const_zero]
  · rw [w 0 r 0 rfl, w 1 r 0 rfl, w 2 r 0 rfl]; split_ifs with c
    exacts [(rows h ps c).1, mul_zero _]
  · rw [w 3 r 1 rfl]; split_ifs with c
    exacts [(rows h ps c).2.1, rfl]
  · rw [w 8 r 2 rfl, sum_congr rfl fun i _ => by
      rw [w (16 + i) r 2 (by rw [if_neg (by omega), if_neg (by omega)]), w (24 + i) r 2 (by rw [if_neg (by omega), if_neg (by omega)])]]
    split_ifs with c
    exacts [(rows h ps c).2.2, by simp]
omit h ps
theorem zone (pl : 64 ≤ T.one.1 ∧ ∀ n < T.len, ∀ w ∈ (T.g n).writes b 0 0, 64 ≤ w.1.1) : (T.circ b A B C).Z := by
  intro s r u j hu
  let e : (ℕ → ℕ → F) →ₗ[F] F := ⟨⟨fun V => V u j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have un : ∀ p : Pl, 64 ≤ p.1 → e (unit p) = 0 := fun p c => if_neg fun q => by rw [← q] at c; omega
  have iv : ∀ n ≤ T.len, (fun a => e (T.forms b n a)) = fun _ => 0 := fun n => by
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro l
      funext a
      simp only [forms]
      by_cases c : a = n
      swap; · simp only [Function.update_of_ne c]; exact congrFun (ih (by omega)) a
      subst c
      have w := fun x m => un _ (pl.2 a l x m)
      simp only [Function.update_self, wire_map, ih (by omega)]
      generalize T.g a = g at w
      cases g <;> simp only [Gd.writes, List.forall_mem_ofFn_iff, List.forall_mem_singleton] at w <;>
        simp [Gd.wire, el, un _ pl.1, w]
  show e ((T.circ b A B C).M s r) = 0
  simp only [circ]
  generalize T.row _ r = n
  split_ifs with l
  · have w := fun x m => un _ (pl.2 n l x m)
    rw [slot_map, iv n l.le]
    generalize T.g n = g at w
    cases g <;> simp only [Gd.writes, List.forall_mem_ofFn_iff, List.forall_mem_singleton] at w <;>
      simp [Gd.slot, tri, oct, el, w]
  · rfl
end Text
end NodeHiding.GadgetLang
