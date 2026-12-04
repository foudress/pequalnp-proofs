import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16802_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16802_aux

theorem PEqualNP.Outside.L_lib_16802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674438161443863050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16802_aux.witness, PEqualNP.Outside.L_lib_16802_aux.basis, by decide, ?_⟩
  decide +kernel
