import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16464_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16464_aux

theorem PEqualNP.Outside.L_lib_16464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10362651680859750400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16464_aux.witness, PEqualNP.Outside.L_lib_16464_aux.basis, by decide, ?_⟩
  decide +kernel
