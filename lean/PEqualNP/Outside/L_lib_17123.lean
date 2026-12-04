import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17123_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17123_aux

theorem PEqualNP.Outside.L_lib_17123 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12574237629280010133 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17123_aux.witness, PEqualNP.Outside.L_lib_17123_aux.basis, by decide, ?_⟩
  decide +kernel
