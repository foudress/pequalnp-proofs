import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149119_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [3]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.and, [10, 12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149119_aux

theorem PEqualNP.Outside.L_meta_149119 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19140299846866176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_149119_aux.witness, PEqualNP.Outside.L_meta_149119_aux.basis, by decide, ?_⟩
  decide +kernel
