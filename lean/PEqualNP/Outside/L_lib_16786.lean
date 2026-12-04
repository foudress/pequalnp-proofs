import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16786_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.and, [13, 14]⟩], 15⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16786_aux

theorem PEqualNP.Outside.L_lib_16786 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14449879156735369215 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16786_aux.witness, PEqualNP.Outside.L_lib_16786_aux.basis, by decide, ?_⟩
  decide +kernel
