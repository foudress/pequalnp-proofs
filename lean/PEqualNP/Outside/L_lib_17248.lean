import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17248_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17248_aux

theorem PEqualNP.Outside.L_lib_17248 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226335969925420895 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17248_aux.witness, PEqualNP.Outside.L_lib_17248_aux.basis, by decide, ?_⟩
  decide +kernel
