import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149094_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149094_aux

theorem PEqualNP.Outside.L_meta_149094 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462676042191121 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149094_aux.witness, PEqualNP.Outside.L_meta_149094_aux.basis, by decide, ?_⟩
  decide +kernel
