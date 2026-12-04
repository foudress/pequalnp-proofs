import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16593_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [10, 15]⟩,
    ⟨.and, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16593_aux

theorem PEqualNP.Outside.L_lib_16593 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557407711031640064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16593_aux.witness, PEqualNP.Outside.L_lib_16593_aux.basis, by decide, ?_⟩
  decide +kernel
