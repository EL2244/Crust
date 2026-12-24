import CircuitFiles.Satisfied
/-! The program's table is the only one that satisfies the circuit with the given input, draws and messages. -/
open Finset Classical
noncomputable section
namespace NodeHiding.Files.Plan
open TowerField
local notation "ι" => algebraMap KK FF
variable {S : Setup KK FF} {kl : ℕ → ℕ → List ℕ} {G : ℕ → ℕ → Lc} {P : Plan} {M : ℕ → FF} {w t : Tbl} {D : P.Draws}

theorem fix_eq {E wd} {t' : Tbl} (s : P.stepsOk = true) (d : P.Dep E) (f : P.Fix S kl (fun _ => true) E wd t)
    (f' : P.Fix S kl (fun _ => true) E wd t') (z : ∀ c, P.tm c = 0 ∨ P.steps.size < P.tm c → t c = t' c) : ∀ n c, P.tm c ≤ n → t c = t' c := by
  intro n
  induction n with
  | zero => exact fun c l => z c (by omega)
  | succ n ih =>
    intro c l
    by_cases q : P.tm c ≤ n; · exact ih c q
    by_cases m : n < P.steps.size; swap; · exact z c (by omega)
    rw [f n m rfl c (by omega), f' n m rfl c (by omega), step_dep d _ fun c q => ih c
      (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (all_iff.mp s n m)).1 c q))]

theorem prog_unique (h : P.ok kl G = true) (s : Sat S (circ kl G) (pub t) (table t)) (z : t 167 = 0) (fr : ∀ c, P.tm c = 0 → t c = w c)
    (dr : ∀ c i, P.by' c = some (.word i) → t c = P.prog S kl M w D c)
    (ms : ∀ c o x, P.by' c = some (.elt o x) → t c = put3 o (P.src S kl M w D x t) c) : t = P.prog S kl M w D := by
  obtain ⟨st, a, b, -, -, -, -, -, o⟩ := ok_all h
  simp only [rowsOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at a
  simp only [blocksOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at b
  simp only [onlyOk, all_iff, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at o
  obtain ⟨⟨o1, o2⟩, o3⟩ := o
  obtain ⟨-, g, k⟩ := (sat_iff (fun k x r y => (a k x r y).1) b.1.2).mp s
  have own : ∀ c, P.tm c ≠ 0 → _ := fun c q => (o3 c (by
    by_contra l; exact q (by rw [tm, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl))).resolve_left q
  have pf := fix_run (S := S) (kl := kl) (sel := fun _ => true) (wd := fun i => if i < 11 then nat D.2.1 i else if i < 15 then
    nat D.2.2.1 (i - 11) else nat D.2.2.2 (i - 15)) st (src_dep (S := S) (kl := kl) (M := M) (w := w) (D := D)) w
  refine funext fun c => fix_eq st src_dep (fun m l _ c e => ?_) pf (fun c q => ?_) _ c le_rfl; swap
  · rcases q with q | q
    · exact (fr c q).trans (prog_free q).symm
    · have := own c (by omega); rw [by', if_neg (by omega)] at this; cases this
  have y : P.by' c = some (P.step m) := by rw [by', if_pos (by omega), e]; rfl
  have u := own c (by omega)
  have v := o1 m l
  have x := (Bool.and_eq_true_iff.mp (all_iff.mp st m l)).2
  have p := pf m l rfl c e
  rw [y] at u
  generalize P.step m = q at y u v x p
  rcases q with ⟨k', o⟩ | ⟨n, i⟩ | ⟨o, x⟩ | i
  · simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, List.isPerm_iff] at u v x
    have hk : k'.Holds t := by
      rcases v with rfl | ⟨⟨v1, v2⟩, v⟩
      · simp [Con.Holds, Con.lhs, z]
      · exact parts_iff.mpr (g _ v1 _ v2) _ v
    have e := ev_perm (t := t) (List.filter_append_perm (fun e => decide (e.1 ∈ o)) k'.c)
    rw [ev_app, ev_perm x.1.2, show List.filter _ k'.c = rest k' o by simp [rest], ← hk] at e
    show _ = put3 o (k'.lhs t + ev t (rest k' o)) c
    rw [← e, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have n := x.1.1.2
    rcases x.2 with l | ⟨l, -⟩
    · obtain ⟨c0, c1, c2, rfl⟩ := len3 l
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, or_false] at n u
      rw [ev_tri, put3, show ⇑(bas.repr _) = _ from funext (pack _ _ _)]
      rcases u with rfl | rfl | rfl <;> simp [nat, List.idxOf_cons, n.1.1, n.1.2, n.2.1]
    · obtain ⟨c0, rfl⟩ := List.length_eq_one_iff.mp l
      obtain rfl := List.mem_singleton.mp u
      have := pack (t c) 0 0 0
      simp only [map_zero, mul_zero, add_zero] at this
      rw [put3, List.idxOf_cons_self, show ev t (tri [c]) = ι (t c) by simp [tri, iF, iK_zero, iK_one]]
      exact this.symm
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at u v
    obtain ⟨⟨rfl, l⟩, u⟩ := u
    have fo := b.1.1 i l
    simp only [Fill.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at fo
    replace o2 := o2 i l
    simp only [stepVal]
    generalize P.fill i = f at u fo o2
    have key : ∀ n y, y < 16384 → f.bt.getD y 0 ≤ n → y % 256 ∈ f.outs ∨ (y % 256 ∈ f.ins ∧ f.bt.getD y 0 = 0) →
        f.run kl (bitAt S t (c / 256)) y = bitAt S t (c / 256) y := fun n => by
      induction n using Nat.strong_induction_on with | _ n ih =>
      rintro y l b' (q | q); swap
      · rw [Fill.run, run_keep _ fun _ _ x => by omega, if_pos q.1]
      obtain ⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩ := (o2 _ q).2 (y / 256) (by omega)
      rw [Nat.div_add_mod] at p1 p2 p3 p4 p5 p6
      obtain ⟨m, em⟩ : ∃ m, f.bt.getD y 0 = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos p1).symm⟩
      simp only [em, Nat.add_sub_cancel] at p2 p3 p4 p5 p6
      have r := fo.1 m p2
      have x : f.run kl (bitAt S t (c / 256)) y = _ := run_fix p2 rfl em fun s s' u => funext fun _ => by
        have p : ∀ l : List ℕ, (∀ y ∈ l, f.bt.getD y 0 ≤ m) → evb s l = evb s' l :=
          fun l q => congrArg List.sum (List.map_congr_left fun y n => u y (q y n))
        simp only [p _ fun y q => r y (List.mem_append_left _ (List.mem_append_left _ q)),
          p _ fun y q => r y (List.mem_append_left _ (List.mem_append_right _ q)), p _ fun y q => r y (List.mem_append_right _ q)]
      rw [← Fill.run] at x
      dsimp only at x
      generalize f.rows.getD m (0, 0) = p at p3 p4 p5 p6 r x
      have v' : ∀ q < 3, ∀ l : List ℕ, (∀ y ∈ l, y ∈ kl q p.1 ∧ y ∈ kl 0 p.1 ++ kl 1 p.1 ++ (kl 2 p.1).erase p.2) →
          evb (f.run kl (bitAt S t (c / 256))) l = evb (bitAt S t (c / 256)) l := fun q a l z =>
        congrArg List.sum (List.map_congr_left fun y n => ih m (by omega) y (b.1.2 q a _ p4 y (z y n).1) (r y (z y n).2) (p6 y (z y n).2))
      rw [x, v' 0 (by omega) _ fun y q => ⟨q, by simp [q]⟩, v' 1 (by omega) _ fun y q => ⟨q, by simp [q]⟩,
        v' 2 (by omega) _ fun y q => ⟨List.mem_of_mem_erase q, by simp [q]⟩, k _ v _ p4,
        show evb _ (kl 2 p.1) = _ from ((List.perm_cons_erase p5).map _).sum_eq, List.map_cons, List.sum_cons, ← evb, add_assoc,
        CharTwo.add_self_eq_zero, add_zero, p3]
    rw [eq_comm, AddEquiv.symm_apply_eq]
    funext j
    rw [key _ _ (by omega) le_rfl (.inl (by rwa [show (256 * j + c % 256) % 256 = c % 256 by omega])), bitAt,
      show (256 * j + c % 256) % 256 = c % 256 by omega, show (256 * j + c % 256) / 256 = j by omega, Nat.div_add_mod, nat_fin]
  · exact ms c o _ y
  · exact (dr c i y).trans p
end NodeHiding.Files.Plan
