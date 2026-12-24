import RamLinearTime.Certificate.Labels
import RamLinearTime.Certificate.Plan
import RamLinearTime.Certificate.Scale

/-!
# Cutting the records into packets

There are `A` blocks of `B` steps. The list `R(p, q)` of the records from block `p` to block `q` is cut into packets of `L` records, of
which only the last is not full. No block sends or receives more than `B` records, which is (5.1), so the network of packets is sparse.
-/

noncomputable section

namespace RamLinearTime.Certificate

open Finset

variable (cell : ℕ → ℕ) (A B L : ℕ)

/-- The writer and the reader of the record that step `i` leaves. -/
def route (i : ℕ) : ℕ × ℕ := (i / B, nextAccess cell i / B)

/-- The name of the `j`th packet from the block `x.1` to the block `x.2`. -/
def packetName (x : ℕ × ℕ) (j : ℕ) : ℕ := x.1 + A * (x.2 + A * j)

/-- The packet that holds the record of step `i`. -/
def packetOf (i : ℕ) : ℕ := packetName A (route cell B i) (position (records cell (A * B) B) (route cell B) i / L)

def network : Network where
  packets := (records cell (A * B) B).image (packetOf cell A B L)
  writer e := e % A
  reader e := e / A % A

variable {cell A B L} {i e : ℕ}

theorem route_forward (mem : i ∈ records cell (A * B) B) : i / B < nextAccess cell i / B ∧ nextAccess cell i / B < A :=
  ⟨(Nat.div_le_div_right (link_of_mem_records mem).1.le).lt_of_ne (mem_records.1 mem).2.2,
    Nat.div_lt_of_lt_mul (mul_comm A B ▸ (mem_records.1 mem).2.1)⟩

/-- The name of a packet tells its writer, its reader and its number. -/
theorem digits_packetOf (mem : i ∈ records cell (A * B) B) :
    (network cell A B L).writer (packetOf cell A B L i) = i / B ∧
    (network cell A B L).reader (packetOf cell A B L i) = nextAccess cell i / B ∧
    packetOf cell A B L i / A / A = position (records cell (A * B) B) (route cell B) i / L := by
  obtain ⟨lt, reader⟩ := route_forward mem
  simp only [network, packetOf, packetName, route, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt reader),
    Nat.div_eq_of_lt, Nat.mod_eq_of_lt, reader, lt.trans reader, zero_add, and_self]

/-- On each route, all the packets but one are full. -/
theorem card_packets_le (P : Finset (ℕ × ℕ)) :
    let G := network cell A B L;
    #{e ∈ G.packets | (G.writer e, G.reader e) ∈ P} * L ≤ #{i ∈ records cell (A * B) B | route cell B i ∈ P} + #P * L := by
  intro G
  rw [← sum_card_fiberwise_eq_card_filter, ← sum_card_fiberwise_eq_card_filter, sum_mul, ← sum_const_nat (s := P) fun _ _ => rfl,
    ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have named : {e ∈ G.packets | (G.writer e, G.reader e) = x} ⊆
      (range (#{i ∈ records cell (A * B) B | route cell B i = x} / L + 1)).image (packetName A x) := by
    intro e he
    obtain ⟨packet, rfl⟩ := mem_filter.1 he
    obtain ⟨i, mem, rfl⟩ := mem_image.1 packet
    rw [(digits_packetOf mem).1, (digits_packetOf mem).2.1]
    exact mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (position_lt mem).le)))
  refine (Nat.mul_le_mul_right L ((card_le_card named).trans card_image_le)).trans ?_
  rw [card_range, Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) L

/-- A block has only `B` steps. -/
theorem card_le_of_in_block {s : Finset ℕ} {p : ℕ} (pos : 0 < B) (step : ℕ → ℕ) (inside : ∀ i ∈ s, step i / B = p)
    (inj : ∀ i ∈ s, ∀ j ∈ s, step i = step j → i = j) : #s ≤ B := by
  refine (card_le_card_of_injOn (t := range B) (step · % B) (fun _ _ => mem_range.2 (Nat.mod_lt _ pos))
    fun i hi j hj (eq : _ % B = _ % B) => inj i hi j hj ?_).trans (card_range B).le
  rw [← Nat.div_add_mod (step i) B, eq, inside i hi, ← inside j hj, Nat.div_add_mod]

theorem network_forward (he : e ∈ (network cell A B L).packets) :
    (network cell A B L).writer e < (network cell A B L).reader e ∧ (network cell A B L).reader e < A := by
  obtain ⟨i, mem, rfl⟩ := mem_image.1 he
  rw [(digits_packetOf mem).1, (digits_packetOf mem).2.1]
  exact route_forward mem

/-- The packets between the pairs of blocks with some property hold the records between these pairs, and at most `A² L` blanks. -/
theorem card_packets_between (P : ℕ → ℕ → Prop) [∀ p q, Decidable (P p q)] :
    let G := network cell A B L;
    #{e ∈ G.packets | P (G.writer e) (G.reader e)} * L ≤
      #{i ∈ records cell (A * B) B | P (i / B) (nextAccess cell i / B)} + A ^ 2 * L := by
  refine le_trans (Nat.mul_le_mul_right L (card_le_card fun e he => ?_))
    ((card_packets_le (cell := cell) (A := A) (B := B) {x ∈ range A ×ˢ range A | P x.1 x.2}).trans
      (Nat.add_le_add (card_le_card fun i => ?_) (Nat.mul_le_mul_right L ((card_filter_le ..).trans (by simp [sq])))))
  · have := network_forward (mem_filter.1 he).1
    simp only [mem_filter, mem_product, mem_range] at he ⊢
    exact ⟨he.1, by omega, he.2⟩
  · simp +contextual [route]

/-- With `A²` packets' worth of steps in a block, the blanks at most double the degrees. -/
theorem sparse_network (pos : 0 < B) (eq : B = A ^ 2 * L) : (network cell A B L).Sparse A (2 * A ^ 2) := by
  have degree {d r : ℕ} (le : d * L ≤ r + A ^ 2 * L) (few : r ≤ B) : d ≤ 2 * A ^ 2 :=
    Nat.le_of_mul_le_mul_right (c := L) (by rw [mul_assoc]; omega) (Nat.pos_of_mul_pos_left (eq ▸ pos))
  refine ⟨fun e he => (network_forward he).1, fun e he => (network_forward he).2, fun p => ?_, fun q => ?_⟩
  · exact degree (card_packets_between fun x _ => x = p) (card_le_of_in_block pos id (fun _ h => (mem_filter.1 h).2) fun _ _ _ _ => id)
  · refine degree (card_packets_between fun _ y => y = q)
      (card_le_of_in_block pos (nextAccess cell) (fun _ h => (mem_filter.1 h).2) fun i hi j hj same => ?_)
    exact (link_of_mem_records (mem_filter.1 hi).1).left_unique (same ▸ link_of_mem_records (mem_filter.1 hj).1)

/-! ## The tags -/

variable (cell A B L) in
/-- No packet has the name 0, which would go from a block to itself. -/
def tag (i : ℕ) : ℕ := if i ∈ records cell (A * B) B then packetOf cell A B L i else 0

theorem tag_eq (mem : i ∈ records cell (A * B) B) : tag cell A B L i = packetOf cell A B L i := ite_eq_left mem

theorem tag_mem_iff : tag cell A B L i ∈ (network cell A B L).packets ↔ i ∈ records cell (A * B) B := by
  refine ⟨fun h => by_contra fun no => ?_, fun mem => tag_eq mem ▸ mem_image_of_mem _ mem⟩
  simpa [tag, no, network] using (network_forward h).1

theorem tag_lt (pos : 0 < B) (eq : B = A ^ 2 * L) (i : ℕ) : tag cell A B L i < A ^ 4 := by
  have blocks : 0 < A := Nat.pos_of_ne_zero (by rintro rfl; simp [eq] at pos)
  rw [tag]
  split_ifs with mem
  · have few : #{j ∈ records cell (A * B) B | route cell B j = route cell B i} ≤ B :=
      card_le_of_in_block pos id (fun _ h => congrArg Prod.fst (mem_filter.1 h).2) fun _ _ _ _ => id
    rw [pow_succ, ← Nat.div_lt_iff_lt_mul blocks, pow_succ, ← Nat.div_lt_iff_lt_mul blocks, (digits_packetOf mem).2.2]
    exact Nat.div_lt_of_lt_mul ((position_lt mem).trans_le (few.trans_eq (eq.trans (mul_comm ..))))
  · positivity

theorem card_tag_le (pos : 0 < L) (he : e ∈ (network cell A B L).packets) : #{i ∈ range (A * B) | tag cell A B L i = e} ≤ L := by
  have inside (i) (hi : i ∈ {i ∈ range (A * B) | tag cell A B L i = e}) : i ∈ records cell (A * B) B ∧
      route cell B i = ((network cell A B L).writer e, (network cell A B L).reader e) ∧
      position (records cell (A * B) B) (route cell B) i / L = e / A / A := by
    obtain ⟨-, rfl⟩ := mem_filter.1 hi
    have mem := tag_mem_iff.1 he
    simp only [tag_eq mem, digits_packetOf mem, mem, route, and_self]
  exact card_le_of_in_block pos _ (fun i hi => (inside i hi).2.2) fun i hi j hj =>
    eq_of_position_eq (inside i hi).1 (inside j hj).1 ((inside i hi).2.1.trans (inside j hj).2.1.symm)

variable (cell) in
/-- Where every record goes. -/
def routing (pos : 0 < B) (eq : B = A ^ 2 * L) : Routing cell where
  toNetwork := network cell A B L
  blocks := A
  blockLength := B
  packetLength := L
  tag := tag cell A B L
  names := A ^ 4
  blocks_le := Nat.le_self_pow (by omega) A
  packet_lt := forall_mem_image.2 fun i mem => tag_eq (L := L) mem ▸ tag_lt pos eq i
  tag_lt := tag_lt pos eq
  forward _ he := (network_forward he).1
  card_le _ := card_tag_le (Nat.pos_of_mul_pos_left (eq ▸ pos))
  sent i j link lt ne := by
    rw [tag_mem_iff, mem_records, nextAccess_eq link]
    exact ⟨link.1.trans lt, lt, ne⟩
  linked i _ h := by
    have mem := tag_mem_iff.1 h
    rw [tag_eq mem]
    exact ⟨(digits_packetOf mem).1, _, link_of_mem_records mem, (digits_packetOf mem).2.1⟩

end RamLinearTime.Certificate
