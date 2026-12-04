import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16828_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 11]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16828_aux

theorem PEqualNP.Outside.L_lib_16828 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (76560094389530126 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16828_aux.witness, PEqualNP.Outside.L_lib_16828_aux.basis, by decide, ?_⟩
  decide +kernel
