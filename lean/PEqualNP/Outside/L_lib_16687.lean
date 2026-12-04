import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16687_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16687_aux

theorem PEqualNP.Outside.L_lib_16687 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708714177175479524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16687_aux.witness, PEqualNP.Outside.L_lib_16687_aux.basis, by decide, ?_⟩
  decide +kernel
