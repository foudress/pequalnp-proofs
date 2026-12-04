import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17117_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17117_aux

theorem PEqualNP.Outside.L_lib_17117 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14827351174054678784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17117_aux.witness, PEqualNP.Outside.L_lib_17117_aux.basis, by decide, ?_⟩
  decide +kernel
