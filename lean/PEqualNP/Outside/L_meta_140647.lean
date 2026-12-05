import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140647_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140647_aux

theorem PEqualNP.Outside.L_meta_140647 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779519515852 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_140647_aux.witness, PEqualNP.Outside.L_meta_140647_aux.basis, by decide, ?_⟩
  decide +kernel
