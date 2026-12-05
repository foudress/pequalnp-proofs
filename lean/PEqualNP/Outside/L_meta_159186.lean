import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159186_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [11, 0]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159186_aux

theorem PEqualNP.Outside.L_meta_159186 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612320770866878 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159186_aux.witness, PEqualNP.Outside.L_meta_159186_aux.basis, by decide, ?_⟩
  decide +kernel
