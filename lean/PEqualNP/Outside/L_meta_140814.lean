import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140814_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [3, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140814_aux

theorem PEqualNP.Outside.L_meta_140814 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967954631622400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_140814_aux.witness, PEqualNP.Outside.L_meta_140814_aux.basis, by decide, ?_⟩
  decide +kernel
