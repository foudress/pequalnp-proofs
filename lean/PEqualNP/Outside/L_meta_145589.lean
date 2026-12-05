import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145589_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145589_aux

theorem PEqualNP.Outside.L_meta_145589 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10308607608055891968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_145589_aux.witness, PEqualNP.Outside.L_meta_145589_aux.basis, by decide, ?_⟩
  decide +kernel
