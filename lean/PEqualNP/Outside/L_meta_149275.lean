import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149275_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149275_aux

theorem PEqualNP.Outside.L_meta_149275 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148895926524400981 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149275_aux.witness, PEqualNP.Outside.L_meta_149275_aux.basis, by decide, ?_⟩
  decide +kernel
