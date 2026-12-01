"""Controles de que limites informativos no se confundan con pruebas aceptadas."""
import unittest
from informe_conron import classify


class VerdictTests(unittest.TestCase):
    def test_acceptance(self):
        self.assertEqual(classify(0,'con-ron: accepted 42 declarations (--verified)','')['status'],
                         'accepted')

    def test_known_limits_are_not_acceptance(self):
        cases=[(3,'con-ron: error: fuel exhausted: Nat.mul'),
               (2,'con-ron: declined: unsupported inductive Example')]
        for code,message in cases:
            result=classify(code,'',message)
            self.assertEqual(result['status'],'declined')
            self.assertFalse(result['accepted'])

    def test_rejections_and_unknown_failures_block(self):
        for code,message in [(1,'con-ron: accepted 42 declarations (--verified)'),
                             (2,'con-ron: declined: non-standard axiom Example'),
                             (3,'con-ron: error: internal checker failure'),
                             (124,'')]:
            self.assertNotIn(classify(code,'',message)['status'],('accepted','declined'))

    def test_multiple_verdicts_block(self):
        result=classify(0,'con-ron: accepted 42 declarations (--verified)',
                        'con-ron: rejected: invalid declaration')
        self.assertEqual(result['status'],'error')


if __name__ == '__main__':
    unittest.main()
