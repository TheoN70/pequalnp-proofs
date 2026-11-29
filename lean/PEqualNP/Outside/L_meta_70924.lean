import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70924

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.and, [12, 17]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.or, [6, 20]⟩, ⟨GateOp.and, [16, 21]⟩, ⟨GateOp.or, [18, 22]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.and, [13, 24]⟩, ⟨GateOp.or, [23, 25]⟩], 26⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_70924

theorem PEqualNP.Outside.L_meta_70924 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9415208574 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70924.C0, PEqualNP.Outside.L_meta_70924.ok0, by decide, by decide, by decide +kernel⟩
