import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152156_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152156_aux

theorem PEqualNP.Outside.L_meta_152156 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248998299520729087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_152156_aux.witness, PEqualNP.Outside.L_meta_152156_aux.basis, by decide, ?_⟩
  decide +kernel
