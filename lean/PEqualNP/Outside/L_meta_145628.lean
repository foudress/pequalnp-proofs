import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145628_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 4]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145628_aux

theorem PEqualNP.Outside.L_meta_145628 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378345435309604812 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145628_aux.witness, PEqualNP.Outside.L_meta_145628_aux.basis, by decide, ?_⟩
  decide +kernel
