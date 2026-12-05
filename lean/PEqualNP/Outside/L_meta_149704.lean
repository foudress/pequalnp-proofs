import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149704_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149704_aux

theorem PEqualNP.Outside.L_meta_149704 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070846240095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149704_aux.witness, PEqualNP.Outside.L_meta_149704_aux.basis, by decide, ?_⟩
  decide +kernel
