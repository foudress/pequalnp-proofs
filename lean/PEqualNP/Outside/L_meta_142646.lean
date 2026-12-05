import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142646_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142646_aux

theorem PEqualNP.Outside.L_meta_142646 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072631615487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142646_aux.witness, PEqualNP.Outside.L_meta_142646_aux.basis, by decide, ?_⟩
  decide +kernel
