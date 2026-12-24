import Vrf.Hash.Secrecy.Proof.Erases
import Vrf.Hash.Graph.Proof.Ties
import Vrf.Hash.Graph.Proof.Serves
/-! # The forward-secure chain tree plays the game of thefts -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset HashGraph Secrecy Secrecy.Forward
variable {X Msg : Type} {g : X → Node} (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape)

abbrev seeded := chains e 1 s.h s.L s.h
theorem seeded_link (c j) : (seeded e s).inputs (.link c j) = [if j < s.L then .link c (j + 1) else seedAt s.h (2 ^ s.h + c)] := by
  simp only [chains, forest, dag]; split_ifs <;> simp_all
/-! ## The states -/
def above (c l : ℕ) : ℕ := (2 ^ s.h + c) / 2 ^ (s.h - l)
def toMake (n c j : ℕ) : Finset Site :=
  ((Icc 1 s.h).filter fun l => first s n l < above s c l).image (fun l => seedAt l (above s c l)) ∪ (Icc (j + 1) s.L).image (.link c)
variable {s}
theorem above_half {c l} (a : l + 1 ≤ s.h) : above s c (l + 1) / 2 = above s c l := by
  rw [above, above, ← Graph.half, show s.h - (l + 1) + 1 = s.h - l by omega]
theorem above_lt {c l} (hc : c < 2 ^ s.h) (a : l ≤ s.h) : above s c l < 2 ^ (l + 1) :=
  Nat.div_lt_of_lt_mul (by rw [← pow_add, show s.h - l + (l + 1) = s.h + 1 by omega, pow_succ]; omega)
theorem above_mem {n c l} (j) (hc : c < 2 ^ s.h) (a : l ≤ s.h) (b : first s n l ≤ above s c l) (A) :
    seedAt l (above s c l) ∈ A ∪ kept s n ∪ toMake s n c j := by
  have := above_lt hc a
  rcases b.eq_or_lt with q | q
  · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (List.mem_toFinset.2
      (List.mem_map.2 ⟨l, mem_depths.2 ⟨a, by omega⟩, by rw [q]⟩))))
  · refine mem_union_right _ (mem_union_left _ (mem_image.2 ⟨l, mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_ne_zero ?_, a⟩, q⟩, rfl⟩))
    rintro rfl
    have := le_first (s := s) (t := n) a; omega
theorem makes {n : ℕ} (p : Fin (1 * 2 ^ s.h) × Fin s.L) (le : n ≤ p.1) :
    (seeded e s).Derives ((seeded e s).pub ∪ kept s n) (toMake s n p.1 p.2) ∧
    (seeded e s).proof p ⊆ (seeded e s).pub ∪ kept s n ∪ toMake s n p.1 p.2 ∧ (toMake s n p.1 p.2).card ≤ s.h + s.L := by
  have hc : p.1.1 < 2 ^ s.h := by simpa using p.1.2
  have up (a) (l : p.2.1 < a) (u : a ≤ s.L) {A} : Site.link p.1 a ∈ A ∪ toMake s n p.1 p.2 :=
    mem_union_right _ (mem_union_right _ (mem_image.2 ⟨a, mem_Icc.2 ⟨l, u⟩, rfl⟩))
  refine ⟨fun v hv => ?_, fun v hv => ?_, (card_union_le ..).trans (add_le_add (card_image_le.trans
    ((card_filter_le ..).trans (by simp))) (card_image_le.trans (by simp)))⟩
  · rcases mem_union.1 hv with m' | m'
    · obtain ⟨_ | l, m, rfl⟩ := mem_image.1 m' <;> simp only [mem_filter, mem_Icc] at m; · omega
      refine ⟨by simp [chains, forest, dag], fun u hu => ?_⟩
      obtain rfl : u = seedAt l (above s p.1 (l + 1) / 2) := by simpa [chains, forest, dag] using hu
      rw [above_half m.1.2]
      refine above_mem _ hc (by omega) (first_le.2 ((first_le.1 (Nat.le_sub_one_of_lt m.2)).trans ?_)) _
      rw [Forward.half m.1.2, ← mul_assoc, ← above_half m.1.2]; exact Nat.mul_le_mul_right _ (by omega)
    · obtain ⟨a, m, rfl⟩ := mem_image.1 m'
      rw [mem_Icc] at m
      refine ⟨by simp [chains, forest, dag], fun u hu => ?_⟩
      rw [seeded_link, List.mem_singleton] at hu; subst hu
      split_ifs with c; · exact up _ (by omega) c
      simpa only [above, Nat.sub_self, pow_zero, Nat.div_one] using
        above_mem p.2 hc le_rfl (first_le.2 (by simpa [above] using le)) (seeded e s).pub
  · unfold seeded chains at hv
    rcases mem_proof.1 hv with rfl | ⟨l, hl, rfl⟩
    · exact up _ (Nat.lt_succ_self _) p.2.2
    · exact mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(l, p.1), by simp [hl, hc], rfl⟩)))

/-! ## The values -/
section
variable {e} {z v : Values s 1 (Fin (2 ^ (s.h + 1)))} (sol : ((seeds s).family e 1).Solves g z v)
abbrev truth (e : Point Node Node Msg ↪ X) (g : X → Node) (v : Values s 1 (Fin (2 ^ (s.h + 1)))) : Site → Node :=
  (seeded e s).val g fun _ => v (0, .seed (Fin.ofNat _ 1))
include sol
theorem truth_seed {l k} (c : l ≤ s.h) (a : 2 ^ l ≤ k) (b : k < 2 ^ (l + 1)) :
    truth e g v (seedAt l k) = v (0, .seed (Fin.ofNat _ k)) := by
  induction l generalizing k with
  | zero => rw [truth, Dag.val_eq, if_neg (by simp [chains, forest, dag]), show k = 1 by omega]
  | succ l ih =>
    refine Eq.trans ?_ ((View.seed 0 _ _ (up_eq c a b)).value sol).symm
    rw [← ih (by omega) (by omega) (by omega), truth, Dag.val_eq, if_pos (by simp [chains, forest, dag])]; rfl
theorem truth_link (c : Fin (2 ^ s.h)) (j : Fin (s.L + 1)) : truth e g v (.link c j) = v (0, .link c j) := by
  rw [truth, Dag.val_eq, if_pos (by simp [chains, forest, dag]), seeded_link]
  induction j using Fin.reverseInduction with
  | last =>
    refine Eq.trans ?_ ((View.seed 0 (.inr c) _ rfl).value sol).symm
    rw [if_neg (by simp), List.map_singleton]
    refine (congrArg (g ∘ e) (if_neg (by simp))).trans (congrArg (fun x => g (e (.secret x _))) ?_)
    exact truth_seed sol le_rfl (by omega) (by omega)
  | cast j ih =>
    rw [(View.step 0 c j).value sol, ← ih, if_pos (by simp), List.map_singleton]
    refine (congrArg (g ∘ e) (if_pos (by simp))).trans (congrArg (fun x => g (e (.step x))) ?_)
    rw [← seeded_link]; exact (Dag.val_eq ..).trans (if_pos (by simp [chains, forest, dag]))
omit sol in
theorem seeded_par (l i a b) : (seeded e s).hashAt g (.fork l i) [a, b] = ChainTree.par (M := Id) (g ∘ e) l i a b := rfl
theorem truth_root : truth e g v (level s.h 0) = v (0, tree s 1) :=
  (val_level seeded_par ..).trans (root_eq sol fun c => truth_link sol c 0)
theorem truth_path (c : Fin (2 ^ s.h)) : path v 0 c = (List.range s.h).map fun l => truth e g v (level l ((c / 2 ^ l) ^^^ 1)) := by
  rw [← path_eq sol (head := fun c => truth e g v (.link c 0)) (fun c => truth_link sol c 0), siblingsI_eq]
  exact List.map_congr_left fun l _ => (val_level seeded_par ..).symm
theorem truth_proof (p : Fin (1 * 2 ^ s.h) × Fin s.L) : pathView p.1 p.2 (proof v 0 (pos p)).1 (proof v 0 (pos p)).2 =
    view (truth e g v) ((seeded e s).proof p) := by
  refine Eq.trans ?_ (pathView_honest seeded_par _ p)
  exact congrArg₂ (pathView _ _) (truth_link sol (pos p).1 p.2.succ).symm
    (path_eq sol (head := fun c => truth e g v (.link c 0)) (fun c => truth_link sol c 0) (pos p).1).symm
omit sol
/-- The stolen state names y as the value of the node u. -/
def Names (o : Owner s) (u : Site) (y : Node) : Prop :=
  (∃ l k, u = seedAt l k ∧ l ≤ s.h ∧ 2 ^ l ≤ k ∧ k < 2 ^ (l + 1) ∧ (k, y) ∈ o.kept) ∨
    ∃ c l, u = level l ((c.1 / 2 ^ l) ^^^ 1) ∧ (o.paths c)[l]? = some y
def parse (o : Owner s) (u : Site) : Node := if h : ∃ y, Names o u y then h.choose else 0
include sol
theorem truth_parse (n) : view (parse (Forward.owner v 0 n)) (kept s n) = view (truth e g v) (kept s n) := funext fun u => by
  refine if_ctx_congr .rfl (fun m => congrArg some ?_) fun _ => rfl
  have : ∃ y, Names (Forward.owner v 0 n) u y := by
    rcases mem_union.1 m with m' | m' <;> clear m
    · obtain ⟨l, m, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m')
      exact ⟨_, .inl ⟨l, _, rfl, (mem_depths.1 m).1, le_first (mem_depths.1 m).1, (mem_depths.1 m).2, List.mem_map.2 ⟨l, m, rfl⟩⟩⟩
    · obtain ⟨⟨l, c⟩, m, rfl⟩ := mem_image.1 m'
      simp only [mem_product, mem_range] at m
      exact ⟨_, .inr ⟨⟨c, m.2⟩, l, rfl, List.getElem?_eq_getElem (by simpa [Forward.owner, path] using m.1)⟩⟩
  rw [parse, dif_pos this]
  have w := this.choose_spec
  generalize this.choose = y at w ⊢
  clear m this
  rcases w with ⟨l, k, rfl, a, b, c, m⟩ | ⟨c, l, rfl, m⟩
  · exact (owner_kept v 0 n _ m).trans (truth_seed sol a b c).symm
  · simp only [Forward.owner, truth_path sol, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff,
      List.getElem_range] at m
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := m; rfl
end

/-! ## The game -/
variable (m : Msg) {N : ℕ} (f : Fin N → Fin (1 * 2 ^ s.h) × Fin s.L) (clock : Fin N →o ℕ)
  (hf : ∀ t, ((f t).1.1, (f t).2.1) = (t / s.L, t % s.L) ∧ clock t = t / s.L)
def moveAct : Move N → Act s 1 | .prove t => .prove 0 (pos (f t)) | .tick _ => .tick 0 | .steal _ => .steal 0
theorem time_ticks (h : List (Move N)) : time 0 (h.map (moveAct f ·, true)) = ticks h := by
  induction h with
  | nil => rfl
  | cons a h ih => cases a <;> simpa [time, ticks, moveAct, List.count_cons] using ih
def states : ((seeded e s).comap f).States (s.h + s.L) where
  state t := kept s (t / s.L)
  work t j := toMake s (t / s.L) (f j).1 (f j).2
  makes _ j le := makes e (f j) ((Nat.div_le_div_right le).trans (Prod.mk.inj (hf j).1).1.ge)
def forwardPlays : Thefts (states e f clock hf) (system s e 1) s.L clock where
  act := moveAct f
  entry t := (0, pos (f t), m)
  readKey k := rootView s.h (k 0)
  read | .prove t, r => r.elim (fun _ => none) fun π => pathView (f t).1 (f t).2 π.1 π.2
       | .tick _, _ => fun _ => none
       | .steal t, o => view (parse o) (kept s (t / s.L))
  out t := chainOut e s m (f t)
  cost := 1
  holds g u h pk σ := ∃ z v, ((seeds s).family e 1).Solves g z v ∧ u = (fun _ => v (0, .seed (Fin.ofNat _ 1))) ∧
    pk = (layout s e 1).pub v ∧ σ = (layout s e 1).state v (h.map (moveAct f ·, true))
  calls _ _ := Prog.Calls.call_one _
  start g y hy := by
    choose sol h using fun z => (Delay.computes _ _ _ _ _ _ _ (family_ok (e := e) (n := 1) sound le_rfl (le_max_left ..)
      (le_max_right ..)) g z).1.exists
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fits.start g sol h ▸ hy)
    exact ⟨_, ⟨z, _, h z, rfl, rfl, rfl⟩, funext fun u =>
      (congrArg (rootView _ · u) (truth_root (h z)).symm).trans (rootView_honest (D := (seeded e s).toDag) (L := s.L) (notMem_empty u))⟩
  step := by
    rintro g _ h _ _ a d ⟨z, v, sol, rfl, rfl, rfl⟩
    refine Sure.of_eq (fits.act g z v _ _ sol) ?_
    have tt := (time_ticks f h).trans d
    cases a with
    | prove t =>
      have c : time 0 (h.map (moveAct f ·, true)) ≤ (pos (f t)).1 := (tt.trans ((hf t).2.trans (Prod.mk.inj (hf t).1).1.symm)).le
      simp only [layout, moveAct] at c ⊢
      simp only [c, if_true, decide_true]
      exact ⟨⟨z, v, sol, rfl, rfl, rfl⟩, rfl, truth_proof sol (f t)⟩
    | tick n => exact ⟨⟨z, v, sol, rfl, rfl, rfl⟩, rfl, funext fun u => by simp [view, View.only, Move.shown]⟩
    | steal t =>
      refine ⟨⟨z, v, sol, rfl, rfl, rfl⟩, rfl, Eq.trans ?_ (truth_parse sol (t / s.L))⟩
      exact congrArg (fun n => view (parse (Forward.owner v 0 n)) _) (tt.trans (hf t).2)
  output := by
    rintro g _ h _ _ i ⟨z, v, sol, rfl, rfl, rfl⟩
    refine ⟨_, fits.output g z v _ _ sol, ?_⟩
    have root : level s.h 0 ∈ ((seeded e s).comap f).pub := by simp [comap, chains, forest]
    rw [chainOut, has_view _ _ _ (mem_union_left _ root),
      view_reads (B := ((seeded e s).comap f).reads i) rfl]
    exact congrArg₂ (fun a b => PMF.pure (g (e (.output a _ _ b m)))) (truth_root sol) (truth_link sol (pos (f i)).1 (f i).2.succ)
  closed h i t no := by
    have f1 t : (f t).1.1 = t / s.L := (Prod.mk.inj (hf t).1).1
    have f2 t : (f t).2.1 = t % s.L := (Prod.mk.inj (hf t).1).2
    rcases h with _ | ⟨j | _ | j, h⟩ <;> intro o
    · exact o
    · exact no _ (.head _) (div_mod_le ((f1 i).symm.trans ((congrArg Fin.val o.2.1).trans (f1 j))) (f2 i ▸ f2 j ▸ o.2.2))
    · exact o
    · have a : ticks h ≤ (f i).1 := time_ticks f h ▸ o.2
      have b : ¬ j.1 < i + s.L := no _ (.head _)
      have := Nat.div_le_div_right (c := s.L) (not_lt.1 b)
      rw [Nat.add_div_right _ s.hL.1, ← f1, ← (hf j).2] at this
      have c : ticks h = clock j := t.1
      omega
theorem survives_of (h1 : Laws.HiddenIsUnpredictable) (h2 : Laws.Plays) (h3 : Erases) : Survives := fun X Msg e s =>
  ⟨fun n => unpredictable_of h1 h2 card_node (h3 X Msg e s n _ le_rfl), fun m _ f clock hf =>
    let ⟨v, z⟩ := laidOut.1 _ _ _ _ _ _ (seeded e s) f _ _ _ (forest_valid (empty_subset _) nofun) (forest_sized (empty_subset _))
    ⟨v, z, states e f clock hf, forwardPlays e m f clock hf, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩⟩
end Vrf.Hash.Graph
