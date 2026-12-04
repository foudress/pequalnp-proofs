import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17194_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [11, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17194_aux

theorem PEqualNP.Outside.L_lib_17194 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3940713811935744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17194_aux.witness, PEqualNP.Outside.L_lib_17194_aux.basis, by decide, ?_⟩
  decide +kernel
