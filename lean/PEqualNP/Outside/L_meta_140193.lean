import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140193_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.and, [5, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140193_aux

theorem PEqualNP.Outside.L_meta_140193 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446515581449404416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140193_aux.witness, PEqualNP.Outside.L_meta_140193_aux.basis, by decide, ?_⟩
  decide +kernel
