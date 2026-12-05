import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144686_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144686_aux

theorem PEqualNP.Outside.L_meta_144686 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782937962086417 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144686_aux.witness, PEqualNP.Outside.L_meta_144686_aux.basis, by decide, ?_⟩
  decide +kernel
