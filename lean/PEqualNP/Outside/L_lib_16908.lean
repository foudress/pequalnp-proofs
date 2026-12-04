import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16908_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16908_aux

theorem PEqualNP.Outside.L_lib_16908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420199328984314357 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16908_aux.witness, PEqualNP.Outside.L_lib_16908_aux.basis, by decide, ?_⟩
  decide +kernel
