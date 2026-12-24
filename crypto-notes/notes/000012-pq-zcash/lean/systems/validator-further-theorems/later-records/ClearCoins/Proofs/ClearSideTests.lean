import NextBlock.Proofs.StateInvariant
/-! What is tested of the clear side. -/
set_option linter.deprecated false
namespace ByteValidator.ClearSideFacts
open LedgerBytes
abbrev Cs := Std.ExtHashMap Str (ℕ × ℕ × Str)
variable {Cn : Str → ℕ → Str → Prop} {α σ : Type}
/-- Every held coin (id, value, address) is in Cn. -/
def In (Cn : Str → ℕ → Str → Prop) (m : Cs) : Prop := ∀ (i : Str) z, m[i]? = some z → Cn i z.1 z.2.2
theorem In.put {m i v r a} (h : In Cn m) (x : Cn i v a) : In Cn (m.insert i (v, r, a)) := fun j z e => by
  rw [Std.ExtHashMap.getElem?_insert] at e
  split at e
  exacts [by cases e; exact eq_of_beq ‹_› ▸ x, h j z e]
theorem In.cut {m i} (h : In Cn m) : In Cn (m.erase i) := fun j z e => by
  rw [Std.ExtHashMap.getElem?_erase] at e
  split at e
  exacts [(nomatch e), h j z e]
theorem for_all {f : α → σ → Except String (ForInStep σ)} (I : σ → Prop) (Q : α → Prop) : ∀ (l : List α) s,
    (∀ a ∈ l, ∀ s, I s → Ends (fun r => ∃ s', r = .yield s' ∧ I s' ∧ Q a) (f a s)) → I s → Ends (fun s' => I s' ∧ ∀ a ∈ l, Q a) (forIn l s f)
  | [], _, _, i => .pure ⟨i, nofun⟩
  | a :: l, s, h, i => by
    rw [List.forIn_cons]
    refine .bind fun r e x y => ?_
    obtain ⟨s', rfl, u, v⟩ := h a (.head _) s i r e
    exact (for_all I Q l s' (fun b m => h b (.tail _ m)) u x y).imp_right (List.forall_mem_cons.2 ⟨v, ·⟩)
theorem takes {f : Str × Str → Cs × ℤ → Except String (ForInStep (Cs × ℤ))} (A : Str → Str) (h : ∀ a s, Ends (fun r => ∃ z, s.1[a.1]? = some z ∧ z.2.2 = A a.2 ∧
    r = .yield (s.1.erase a.1, s.2 - z.1)) (f a s)) : ∀ (l : List (Str × Str)) (s : Cs × ℤ), In Cn s.1 →
    Ends (fun s' : Cs × ℤ => In Cn s'.1 ∧ ∃ vs : List ℕ, List.Forall₂ (fun a v => Cn a.1 v (A a.2)) l vs ∧ s'.2 = s.2 - (vs.sum : ℕ)) (forIn l s f)
  | [], _, i => .pure ⟨i, [], .nil, by simp⟩
  | a :: l, s, i => by
    rw [List.forIn_cons]
    refine .bind fun r e x y => ?_
    obtain ⟨z, u, v, rfl⟩ := h a s r e
    obtain ⟨j, vs, p, q⟩ := takes A h l _ i.cut x y
    exact ⟨j, z.1 :: vs, .cons (v ▸ i _ z u) p, by rw [q, List.sum_cons]; push_cast; omega⟩
theorem coins_eq : ∀ {l : List Str} {r}, l.mapM coinOf = .ok r → r = l.map fun x => (val (x.take 8), x.drop 20)
  | [], _, h => (pure_ok.1 h).symm
  | _ :: _, _, h => by
    simp only [List.mapM_cons, coinOf, bind_ok, pure_ok] at h
    obtain ⟨_, ⟨-, -, rfl⟩, _, e, rfl⟩ := h
    exact congrArg _ (coins_eq e)
variable {P : α → Prop} {k : Except String α} {c : Prop} [Decidable c] {p q r : Bool} {e e' e'' : String}
theorem when1 (h : (c → p) → Ends P k) : Ends P (if c then need p e >>= fun _ => k else k) := by
  split; exacts [.bind fun _ x => h fun _ => need_ok x, h (absurd · ‹_›)]
theorem when2 (h : (c → q) → Ends P k) : Ends P (if c then need p e >>= fun _ => need q e' >>= fun _ => k else k) := by
  split; exacts [.bind fun _ _ => .bind fun _ x => h fun _ => need_ok x, h (absurd · ‹_›)]
theorem when3 (h : (c → q) → Ends P k) : Ends P (if c then need p e >>= fun _ => need q e' >>= fun _ => need r e'' >>= fun _ => k else k) := by
  split; exacts [.bind fun _ _ => .bind fun _ x => .bind fun _ _ => h fun _ => need_ok x, h (absurd · ‹_›)]
/-- The coins l, made under the txid m at the date y, are in Cn. -/
def Made (Cn : Str → ℕ → Str → Prop) (m : Str) (y : ℕ) (l : List Str) : Prop := ∀ o ∈ l.zipIdx, Cn (m ++ le 2 o.2 ++ le 4 y) (val (o.1.take 8)) (o.1.drop 20)
theorem Made.mem {m y l} (h : Made Cn m y l) : ∀ a ∈ (l.map fun x => (val (x.take 8), x.drop 20)).zipIdx, Cn (m ++ le 2 a.2 ++ le 4 y) a.1.1 a.1.2 := by
  rw [List.zipIdx_map, List.forall_mem_map]; exact h
def outs (y : Mined × Ext) : List Str := chunks 52 (y.2.tp.getD (2 + 38 * y.1.ids.length) 0).1 (y.2.tp.drop (3 + 38 * y.1.ids.length))
/-- The route, the ring's opening, the signature, the addresses and values of the coins taken. -/
def Took (c : Cfg) (Cn : Str → ℕ → Str → Prop) (y : Mined × Ext) : Prop := let x := y.2; let h := y.1.st.headD default; let ro := (x.tp.getD 0 0).1; let ni := y.1.ids.length
  let kd := sub x.ev 100 64; let LS := if ro = 2 then tq 1 (1 :: x.ev.take 64) else []
  (y.1.f.tl ≠ 0 → (ro = 0 ∨ ro = 1 ∨ ro = 2) ∧ (ro = 0 ↔ ni = 0)) ∧
  (ro = 1 → name (H (two 13 y.1.f.n (x.ev.take 32 ++ zero 8 ++ sub x.ev 32 4) (H (two 14 3 (sub x.ev 36 64) kd)))) = h.a) ∧
  (ro = 2 → RefusalTests.slh (x.ev.take 32) (ascii "pq clear") (h.m ++ LS) x.sig) ∧ ∃ vs : List ℕ, List.Forall₂ (fun a v => Cn a.1 v
    (tq 2 (if ro = 1 then tq 0 (a.2.take 32 ++ c.pid ++ kd) ++ a.2.drop 32 else a.2.drop 32 ++ tq 4 (a.2.take 32 ++ LS))))
    (y.1.ids.zip (chunks 64 ni (x.ev.drop (x.ev.length - 64 * ni)))) vs ∧ (((outs y).map fun o => val (o.take 8)).sum : ℕ) = (vs.sum : ℕ) + y.1.f.vbal
theorem sums (f : Str → ℕ × Str) (n : ℕ) (l : List Str) : ((l.map fun o => (f o).1).sum : ℕ) = n + (0 - n - (l.map ((fun a => -(a.1 : ℤ)) ∘ f)).sum) := by
  induction l <;> simp_all; omega
attribute [local irreducible] H RefusalTests.slh tq name in
theorem more_own (c net g ru s s') (m : MS) (b) (k : Blk) : let c0 := k.cols.getD 0 []; let nc := ((leb 0 5).run' [c0]).getD 0; let a := (lebE 5 nc).length; let cb := sub c0 a (52 * nc)
    Ends (fun m' => c0.length = a + 52 * nc + (lebE 5 k.ms.length).length + 83 * k.ms.length ∧ ∀ Cn, In Cn m.coins →
      (∀ y ∈ k.ys.zip k.xs, Made Cn (y.1.st.headD default).m (if y.1.ids.length = 0 then val (b.take 4) else 0) (outs y)) → Made Cn (tq 3 cb) (val (b.take 4)) (chunks 52 nc cb) →
      In Cn m'.coins ∧ ∀ y ∈ k.ys.zip k.xs, Took c Cn y) (more c net ru g s s' m b k) := by
  unfold more
  dsimp only
  refine .bind fun _ _ => .bind fun _ y => .bind fun _ _ => .bind fun _ _ => .bind fun _ u => .bind fun r e => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ =>
    .bind fun _ o => .bind fun t v => ?_
  rw [(of_decide_eq_true (need_ok y)).1]
  suffices w : _ by repeat' first | exact .pure ⟨(of_decide_eq_true (need_ok u)).2.2.1, w⟩ | exact .throw | refine .bind fun _ _ => ?_ | split
  intro Cn i m1 m2
  obtain ⟨j, q⟩ := for_all (In Cn ·.2.2.2.2.2.1) (Took c Cn) _ _ (fun z n s i => by
    refine .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun _ _ => .bind fun l o => when3 fun p1 => .bind fun _ _ => when1 fun p2 =>
      .bind fun s1 e1 => when2 fun p3 => .bind fun s2 e2 => .bind fun _ p4 => ?_
    cases coins_eq o
    obtain ⟨j, vs, a1, a2⟩ := takes (Cn := Cn) (fun e => tq 2 (if (z.2.tp.getD 0 0).1 = 1 then tq 0 (e.take 32 ++ c.pid ++ sub z.2.ev 100 64) ++ e.drop 32 else
      e.drop 32 ++ tq 4 (e.take 32 ++ if (z.2.tp.getD 0 0).1 = 2 then tq 1 (1 :: z.2.ev.take 64) else []))) (fun a s => by
      generalize tq 2 _ = A
      split
      exacts [.bind fun _ _ => .bind fun _ x => .pure ⟨_, ‹_›, of_decide_eq_true (need_ok x), rfl⟩, .bind nofun]) _ _ i _ e1
    have a3 := for_sum (·.2.2) (fun a => -(a.1.1 : ℤ)) (fun a s => .bind fun _ _ => .pure ⟨_, rfl, (sub_neg_eq_add _ _).symm⟩) _ _ _ e2
    refine .pure ⟨_, rfl, (for_all (In Cn ·.1) (fun _ => True) _ _ (fun a x s i => .bind fun _ _ => .pure ⟨_, rfl, i.put ((m1 z n).mem a x), trivial⟩) j _ e2).1,
      fun x => (of_decide_eq_true (p1 x)).imp_right And.left, fun x => of_decide_eq_true (p2 x), p3, vs, a1, ?_⟩
    rw [← of_decide_eq_true (need_ok p4), a3, a2, show (fun a : (ℕ × Str) × ℕ => -(a.1.1 : ℤ)) = (fun a => -(a.1 : ℤ)) ∘ Prod.fst from rfl, ← List.map_map,
      List.zipIdx_map_fst, List.map_map, outs]
    exact sums (fun x => (val (x.take 8), x.drop 20)) _ _) i _ e
  cases coins_eq o
  exact ⟨(for_all (In Cn) (fun _ => True) _ _ (fun a x s i => .bind fun _ _ => .pure ⟨_, rfl, i.put (m2.mem a x), trivial⟩) j _ v).1, q⟩
end ByteValidator.ClearSideFacts
#print axioms ByteValidator.ClearSideFacts.more_own
