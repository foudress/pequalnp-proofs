import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146308_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146308_aux

theorem PEqualNP.Outside.L_meta_146308 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723399520851790860 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146308_aux.witness, PEqualNP.Outside.L_meta_146308_aux.basis, by decide, ?_⟩
  decide +kernel
