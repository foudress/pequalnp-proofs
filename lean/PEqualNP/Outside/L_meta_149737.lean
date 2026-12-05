import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149737_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149737_aux

theorem PEqualNP.Outside.L_meta_149737 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57646075028226240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149737_aux.witness, PEqualNP.Outside.L_meta_149737_aux.basis, by decide, ?_⟩
  decide +kernel
