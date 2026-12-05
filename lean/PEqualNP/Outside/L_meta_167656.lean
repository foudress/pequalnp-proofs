import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167656_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.not, [12]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167656_aux

theorem PEqualNP.Outside.L_meta_167656 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361788826462803205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_167656_aux.witness, PEqualNP.Outside.L_meta_167656_aux.basis, by decide, ?_⟩
  decide +kernel
