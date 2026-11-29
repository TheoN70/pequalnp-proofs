import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62908

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.and, [15, 10]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.and, [16, 18]⟩], 19⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_62908

theorem PEqualNP.Outside.L_meta_62908 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789089 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62908.C0, PEqualNP.Outside.L_meta_62908.ok0, by decide, by decide, by decide +kernel⟩
