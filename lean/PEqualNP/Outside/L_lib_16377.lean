import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16377_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [16, 10]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16377_aux

theorem PEqualNP.Outside.L_lib_16377 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67835400997218978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16377_aux.witness, PEqualNP.Outside.L_lib_16377_aux.basis, by decide, ?_⟩
  decide +kernel
