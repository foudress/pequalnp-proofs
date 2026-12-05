import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142296_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142296_aux

theorem PEqualNP.Outside.L_meta_142296 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889312361085464816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_142296_aux.witness, PEqualNP.Outside.L_meta_142296_aux.basis, by decide, ?_⟩
  decide +kernel
