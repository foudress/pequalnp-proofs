import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141510_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141510_aux

theorem PEqualNP.Outside.L_meta_141510 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18377782704399384575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141510_aux.witness, PEqualNP.Outside.L_meta_141510_aux.basis, by decide, ?_⟩
  decide +kernel
