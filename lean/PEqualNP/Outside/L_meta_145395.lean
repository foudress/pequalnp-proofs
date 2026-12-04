import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145395_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145395_aux

theorem PEqualNP.Outside.L_meta_145395 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3616390501620514816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145395_aux.witness, PEqualNP.Outside.L_meta_145395_aux.basis, by decide, ?_⟩
  decide +kernel
