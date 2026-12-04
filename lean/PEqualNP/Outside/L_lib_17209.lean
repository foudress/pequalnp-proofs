import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17209_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [11, 3]⟩,
    ⟨.or, [0, 11]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.and, [7, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17209_aux

theorem PEqualNP.Outside.L_lib_17209 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374950436751823121 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17209_aux.witness, PEqualNP.Outside.L_lib_17209_aux.basis, by decide, ?_⟩
  decide +kernel
