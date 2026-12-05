import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140727_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140727_aux

theorem PEqualNP.Outside.L_meta_140727 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446683364346808456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140727_aux.witness, PEqualNP.Outside.L_meta_140727_aux.basis, by decide, ?_⟩
  decide +kernel
