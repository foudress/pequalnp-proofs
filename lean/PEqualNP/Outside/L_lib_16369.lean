import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16369_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16369_aux

theorem PEqualNP.Outside.L_lib_16369 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12313029474506510609 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16369_aux.witness, PEqualNP.Outside.L_lib_16369_aux.basis, by decide, ?_⟩
  decide +kernel
