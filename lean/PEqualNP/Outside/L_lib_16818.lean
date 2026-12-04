import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16818_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.or, [2, 10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16818_aux

theorem PEqualNP.Outside.L_lib_16818 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433163772606136521 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16818_aux.witness, PEqualNP.Outside.L_lib_16818_aux.basis, by decide, ?_⟩
  decide +kernel
